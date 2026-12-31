/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.FieldTheory.PurelyInseparable.Tower
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.PolynomialAlgebra
import TauCeti.FieldTheory.IntermediateField.Adjoin.BaseChange
import TauCeti.FieldTheory.PurelyInseparable.BaseChange
import TauCeti.RingTheory.IsTensorProduct.Pushout
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.LocalRing.ResidueField.Fiber.Length
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Multiplicities of a base change and inseparable degrees

Let `E / F` and `F' / F` be field extensions, and let `A = F' ⊗[F] E`. For a prime `P` of `A` with
residue field `κ(P)`, the length `e(P)` of the local ring `A_P`, which is the ramification index of
`P` over `F'` (`Ideal.ramificationIdx_eq_length_of_field`), satisfies

`e(P) · [κ(P) : F']_i = [E : F]_i`

(`Ideal.ramificationIdx_mul_finInsepDegree_residueField`), where infinite lengths and degrees are
read as zero. In particular all these lengths are one if `E / F` is separable
(`Ideal.ramificationIdx_eq_one_of_isPushout_of_isSeparable`).

*Proof.* Suppose first that `E / F` is algebraic, and let `S` be the separable closure of `F` in
`E`. Then `B = F' ⊗[F] S` is reduced and integral over `F'`, so its primes `q` have length one, and
their residue fields are separable over `F'`. As `E / S` is purely inseparable, the fibre
`κ(q) ⊗[S] E` of `A = B ⊗[S] E` over `q` has only one prime, and its residue field is purely
inseparable over `κ(q)`. So the length of the fibre times the degree of the residue field is
`[E : S] = [E : F]_i`. If `E / F` is not algebraic, then both sides are zero: if `A_P` has finite
length, then an element of `E` transcendental over `F` stays transcendental over `F'` in `κ(P)`.
-/

public section

open Module Polynomial
open scoped TensorProduct

namespace Ideal

variable {F E F' A : Type*} [Field F] [Field E] [Field F'] [CommRing A] [Algebra F E]
  [Algebra F F'] [Algebra E A] [Algebra F' A] [Algebra F A] [IsScalarTower F E A]
  [IsScalarTower F F' A] [Algebra.IsPushout F F' E A]

/-- The case in which `E / F` is not algebraic: then `A_P` has infinite length or `κ(P) / F'` is not
algebraic. Indeed, a nonzero polynomial over `F'` in an element of `E` transcendental over `F` is
not a zero divisor in `A_P`, so it is not in the maximal ideal if that is nilpotent. -/
private theorem ramificationIdx_mul_finInsepDegree_of_not_isAlgebraic
    (h : ¬ Algebra.IsAlgebraic F E) (P : Ideal A) [P.IsPrime] :
    P.ramificationIdx F' * Field.finInsepDegree F' P.ResidueField = 0 := by
  by_contra hne
  obtain ⟨he, hi⟩ := Nat.mul_ne_zero_iff.1 hne
  have : FiniteDimensional (separableClosure F' P.ResidueField) P.ResidueField :=
    .of_finrank_pos (Nat.pos_of_ne_zero hi)
  have : Algebra.IsAlgebraic F' P.ResidueField := .trans _ (separableClosure F' P.ResidueField) _
  rw [ramificationIdx_eq_length_of_field] at he
  have : IsArtinianRing (Localization.AtPrime P) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.1 <| Module.length_ne_top_iff.1 fun h ↦
      he (by rw [h, ENat.toNat_top])).2
  -- Let `F[X]` act on `E` through a transcendental element `t`. Then `A` is `F'[X] ⊗[F[X]] E`,
  -- which is flat over `F'[X]`.
  obtain ⟨t, ht⟩ := Algebra.transcendental_iff_not_isAlgebraic.2 h
  let := Polynomial.algebra F F'
  let := (aeval (R := F) t).toRingHom.toAlgebra
  have : IsScalarTower F F[X] E := .of_algebraMap_eq' (aeval (R := F) t).comp_algebraMap.symm
  have : Module.IsTorsionFree F[X] E :=
    isTorsionFree_iff_algebraMap_injective.2 (transcendental_iff_injective.1 ht)
  obtain ⟨_, _, _, _, _, _⟩ :=
    Algebra.IsPushout.exists_algebra_isPushout_of_tower F F[X] F' F'[X] E A
  have : Module.Flat F'[X] A :=
    .isBaseChange F[X] F'[X] E A (Algebra.IsPushout.out (R := F[X]) (R' := E))
  have : Module.Flat F'[X] (Localization.AtPrime P) := .trans F'[X] A _
  -- The image of `X` in `κ(P)` is a root of a nonzero polynomial `p`, so `p` is nilpotent in `A_P`.
  obtain ⟨p, hp, hpP⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F')
    (algebraMap F'[X] P.ResidueField X)
  have hpP : algebraMap F'[X] P.ResidueField p = 0 := by
    rwa [← IsScalarTower.coe_toAlgHom' F', aeval_algHom_apply, aeval_X_left_apply] at hpP
  have hmem : algebraMap F'[X] (Localization.AtPrime P) p ∈ IsLocalRing.maximalIdeal _ := by
    rwa [← IsLocalRing.residue_eq_zero_iff]
  obtain ⟨n, hn⟩ := Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.2 hmem
  have hreg := (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Localization.AtPrime P)
    (mem_nonZeroDivisors_of_ne_zero hp)).pow n
  exact one_ne_zero (hreg (by simp [Algebra.smul_def, hn]) : (1 : Localization.AtPrime P) = 0)

/-- The case of a purely inseparable extension `E / S`: the base change `T` of `E` to a separable
extension `L` of `F'` has only one prime `Q`, and the length of `T` times the inseparable degree of
`κ(Q) / F'` is `[E : S]`. -/
private theorem ramificationIdx_mul_finInsepDegree_of_isPurelyInseparable {S L T : Type*} [Field S]
    [Field L] [CommRing T] [Algebra S E] [Algebra S L] [Algebra E T] [Algebra L T] [Algebra S T]
    [IsScalarTower S E T] [IsScalarTower S L T] [Algebra.IsPushout S L E T]
    [IsPurelyInseparable S E] [Algebra F' L] [Algebra F' T] [IsScalarTower F' L T]
    [Algebra.IsSeparable F' L] (Q : Ideal T) [Q.IsPrime] :
    Q.ramificationIdx L * Field.finInsepDegree F' Q.ResidueField = finrank S E := by
  let e := PrimeSpectrum.comapEquiv (Algebra.IsPushout.equiv S L E T).toRingEquiv
  have : Subsingleton (PrimeSpectrum T) := e.symm.toEquiv.subsingleton
  have : IsPurelyInseparable L Q.ResidueField :=
    TauCeti.IntermediateField.isPurelyInseparable_of_adjoin_image_eq_top S
      (Q.adjoin_image_algebraMap_residueField_eq_top (IntermediateField.adjoin_univ S E))
  -- `T` is local with maximal ideal `Q`, so it is its own localization at `Q`.
  have hQ : ∀ x ∈ Q.primeCompl, IsUnit x := fun x hx ↦ by
    by_contra h
    obtain ⟨m, hm, hxm⟩ := exists_max_ideal_of_mem_nonunits h
    obtain rfl : m = Q := congrArg PrimeSpectrum.asIdeal
      (Subsingleton.elim (⟨m, hm.isPrime⟩ : PrimeSpectrum T) ⟨Q, ‹_›⟩)
    exact hx hxm
  let i := (IsLocalization.atUnits T Q.primeCompl
    (S := Localization.AtPrime Q) hQ).restrictScalars L
  rw [← Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic F' L,
    Algebra.IsSeparable.finInsepDegree_eq, one_mul, IsPurelyInseparable.finInsepDegree_eq,
    ramificationIdx_eq_length_of_field]
  exact (TauCeti.finrank_eq_length_mul_finrank_residueField L (Localization.AtPrime Q) _).symm.trans
    (i.toLinearEquiv.finrank_eq.symm.trans
      ((Algebra.IsPushout.equiv S L E T).toLinearEquiv.finrank_eq.symm.trans
        Module.finrank_baseChange))

/-- The case of a separable algebraic extension `S / F`: the base change `B` of `S` to `F'` is
reduced and integral over `F'`, so its local rings are fields. -/
private theorem ramificationIdx_eq_one_of_isPushout {S B : Type*} [Field S] [CommRing B]
    [Algebra F S] [Algebra S B] [Algebra F' B] [Algebra F B] [IsScalarTower F S B]
    [IsScalarTower F F' B] [Algebra.IsPushout F F' S B] [Algebra.IsSeparable F S] (q : Ideal B)
    [q.IsPrime] : q.ramificationIdx F' = 1 := by
  have : Algebra.IsPushout F S F' B := .symm ‹_›
  have : IsReduced (F ⊗[F] F') :=
    isReduced_of_injective (Algebra.TensorProduct.lid F F') (AlgEquiv.injective _)
  have : IsReduced (S ⊗[F] F') :=
    TauCeti.isReduced_tensorProduct_of_isReduced_of_isSeparable F (E := F) F'
  have : IsReduced B :=
    isReduced_of_injective (Algebra.IsPushout.equiv F S F' B).symm (AlgEquiv.injective _)
  have : Algebra.IsIntegral F' B :=
    .of_surjective (Algebra.IsPushout.equiv F F' S B).toAlgHom (AlgEquiv.surjective _)
  have : Ring.KrullDimLE 0 B := .mk₀ fun I _ ↦
    isMaximal_of_isIntegral_of_isMaximal_under (R := F') I inferInstance
  have : Ring.KrullDimLE 0 (Localization.AtPrime q) :=
    .of_isLocalization q (mem_minimalPrimes_iff_isPrime.2 ‹_›) _
  let := (Ring.KrullDimLE.isField_of_isReduced (R := Localization.AtPrime q)).toField
  rw [ramificationIdx_eq_length_of_field, Module.length_eq_one, ENat.toNat_one]

/-- The formula for `E / F` from an intermediate field `S` which is separable over `F` and over
which `E` is purely inseparable: then `e(P) · [κ(P) : F']_i` is `[E : S]`. -/
private theorem ramificationIdx_mul_finInsepDegree_of_isSeparable (S : Type*) [Field S]
    [Algebra F S] [Algebra S E] [IsScalarTower F S E] [Algebra.IsSeparable F S]
    [IsPurelyInseparable S E] (P : Ideal A) [P.IsPrime] :
    P.ramificationIdx F' * Field.finInsepDegree F' P.ResidueField = finrank S E := by
  -- Let `B` be `F' ⊗[F] S`. Then `A` is `B ⊗[S] E`, which is flat over `B`.
  let B := F' ⊗[F] S
  let := Algebra.TensorProduct.rightAlgebra (R := F) (A := F') (B := S)
  obtain ⟨_, _, _, _, _, _⟩ := Algebra.IsPushout.exists_algebra_isPushout_of_tower F S F' B E A
  have : Module.Flat B A := .isBaseChange S B E A (Algebra.IsPushout.out (R := S) (R' := E))
  -- The residue field of `B` at the prime `q` below `P` is generated over `F'` by `S`, so it is
  -- separable.
  let q := P.under B
  have : Algebra.IsSeparable F' q.ResidueField := by
    rw [← separableClosure.eq_top_iff, eq_top_iff,
      ← q.adjoin_image_algebraMap_residueField_eq_top (IntermediateField.adjoin_univ F S),
      IntermediateField.adjoin_le_iff]
    rintro _ ⟨x, -, rfl⟩
    exact mem_separableClosure_iff.2 (((Algebra.IsSeparable.isSeparable F x).map
      (IsScalarTower.toAlgHom F S q.ResidueField) (RingHom.injective _)).tower_top F')
  -- The fibre of `A` at `q` is `κ(q) ⊗[B] A = κ(q) ⊗[S] E`.
  obtain ⟨_, _, _, _⟩ :=
    Algebra.IsPushout.exists_algebra_tensorProduct_isPushout S E B A q.ResidueField
  let r : q.primesOver A := ⟨P, ‹_›, inferInstance⟩
  rw [ramificationIdx_tower q P, ramificationIdx_eq_one_of_isPushout (F := F) (S := S) q, one_mul,
    ← q.ramificationIdx_primesOverOrderIsoFiber r,
    Field.finInsepDegree_eq_of_equiv F' _ _ (q.primesOverResidueFieldFiberAlgEquiv F' r)]
  exact ramificationIdx_mul_finInsepDegree_of_isPurelyInseparable (S := S) (E := E) _

variable (F E) in
/-- **Multiplicities of a base change and inseparable degrees.** Let `E / F` and `F' / F` be field
extensions, and let `A` be `F' ⊗[F] E`, or any other pushout of `F'` and `E` over `F`. For every
prime `P` of `A`, `e(P) · [κ(P) : F']_i = [E : F]_i`, where `e(P)` is the ramification index of `P`
over `F'`, that is, the length of the local ring `A_P` (`Ideal.ramificationIdx_eq_length_of_field`).
Infinite lengths and inseparable degrees are read as zero, and so is `[E : F]_i` if `E / F` is not
algebraic. -/
theorem ramificationIdx_mul_finInsepDegree_residueField (P : Ideal A) [P.IsPrime] :
    P.ramificationIdx F' * Field.finInsepDegree F' P.ResidueField = Field.finInsepDegree F E := by
  -- `[E : F]_i` is by definition the degree of `E` over the separable closure of `F` in it.
  by_cases h : Algebra.IsAlgebraic F E
  · have : IsPurelyInseparable (separableClosure F E) E :=
      separableClosure.isPurelyInseparable F E
    exact ramificationIdx_mul_finInsepDegree_of_isSeparable (F := F) (separableClosure F E) P
  · rw [ramificationIdx_mul_finInsepDegree_of_not_isAlgebraic h P, eq_comm]
    refine finrank_of_not_finite fun _ ↦ h ?_
    exact .trans F (separableClosure F E) E

include F E in
/-- If `E / F` is separable, then the local rings of `F' ⊗[F] E` have length one, for every field
extension `F' / F`. -/
theorem ramificationIdx_eq_one_of_isPushout_of_isSeparable [Algebra.IsSeparable F E]
    (P : Ideal A) [P.IsPrime] : P.ramificationIdx F' = 1 :=
  ramificationIdx_eq_one_of_isPushout (F := F) (S := E) P

end Ideal
