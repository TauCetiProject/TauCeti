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
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.LocalRing
import TauCeti.FieldTheory.IntermediateField.Adjoin.BaseChange
import TauCeti.FieldTheory.PurelyInseparable.BaseChange
import TauCeti.RingTheory.IsTensorProduct.Pushout
import TauCeti.RingTheory.LocalRing.ResidueField.Fiber.Length
import TauCeti.RingTheory.TensorProduct.BaseChange.ResidueDegree

/-!
# Multiplicities of a base change and inseparable degrees

Let `E / F` be a finite field extension, let `F' / F` be an arbitrary field extension, and let
`A = F' ⊗[F] E`. For a prime `P` of `A` with residue field `κ(P)`, the length `e(P)` of the local
ring `A_P`, which is the ramification index of `P` over `F'`
(`Ideal.ramificationIdx_eq_length_of_field`), satisfies

`e(P) · [κ(P) : F']_i = [E : F]_i`

(`Ideal.ramificationIdx_mul_finInsepDegree_residueField`). In particular all these lengths are one
if `E / F` is separable (`Ideal.ramificationIdx_eq_one_of_isPushout_of_isSeparable`).

*Proof.* Let `S` be the separable closure of `F` in `E`. Then `B = F' ⊗[F] S` is unramified over
`F'`, so its primes `q` have length one and residue fields separable over `F'`. As `E / S` is purely
inseparable, the fibre `κ(q) ⊗[S] E` of `A = B ⊗[S] E` over `q` has only one prime, and its residue
field is purely inseparable over `κ(q)`. So the length of the fibre times the degree of the residue
field is `[E : S] = [E : F]_i`.
-/

public section

open Module

namespace Ideal

variable {F E F' A : Type*} [Field F] [Field E] [Field F'] [CommRing A] [Algebra F E]
  [Algebra F F'] [Algebra E A] [Algebra F' A] [Algebra F A] [IsScalarTower F E A]
  [IsScalarTower F F' A] [Algebra.IsPushout F F' E A]

/-- The case of a purely inseparable extension `E / S`: the base change `T` of `E` to a separable
extension `L` of `F'` has only one prime `Q`, and the length of `T` times the inseparable degree of
`κ(Q) / F'` is `[E : S]`. -/
private theorem ramificationIdx_mul_finInsepDegree_of_isPurelyInseparable {S L T : Type*} [Field S]
    [Field L] [CommRing T] [Algebra S E] [Algebra S L] [Algebra E T] [Algebra L T] [Algebra S T]
    [IsScalarTower S E T] [IsScalarTower S L T] [Algebra.IsPushout S L E T] [FiniteDimensional S E]
    [IsPurelyInseparable S E] [Algebra F' L] [Algebra F' T] [IsScalarTower F' L T]
    [Algebra.IsSeparable F' L] (Q : Ideal T) [Q.IsPrime] :
    Q.ramificationIdx L * Field.finInsepDegree F' Q.ResidueField = finrank S E := by
  have : Algebra.IsPushout S E L T := .symm ‹_›
  let e := PrimeSpectrum.comapEquiv (Algebra.IsPushout.equiv S L E T).toRingEquiv
  have : Subsingleton (PrimeSpectrum T) := e.symm.toEquiv.subsingleton
  let := uniqueOfSubsingleton (⟨Q, ‹_›⟩ : PrimeSpectrum T)
  have : IsPurelyInseparable L Q.ResidueField :=
    TauCeti.IntermediateField.isPurelyInseparable_of_adjoin_image_eq_top S
      (Q.adjoin_image_algebraMap_residueField_eq_top (IntermediateField.adjoin_univ S E))
  rw [← Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic F' L,
    Algebra.IsSeparable.finInsepDegree_eq, one_mul, IsPurelyInseparable.finInsepDegree_eq,
    ramificationIdx_eq_length_of_field,
    TauCeti.finrank_eq_finsum_length_mul_finrank_residueField_of_isPushout S E L T, finsum_unique]
  rfl

/-- The formula for `E / F` from an intermediate field `S` such that `E / S` is purely inseparable
and the base change `B` of `S` to `F'` is unramified over `F'`: then `e(P) · [κ(P) : F']_i` is
`[E : S]`. -/
private theorem ramificationIdx_mul_finInsepDegree_of_formallyUnramified {S B : Type*} [Field S]
    [CommRing B] [Algebra F S] [Algebra S E] [IsScalarTower F S E] [FiniteDimensional S E]
    [IsPurelyInseparable S E] [Algebra S B] [Algebra F' B] [Algebra F B] [IsScalarTower F S B]
    [IsScalarTower F F' B] [Algebra.IsPushout F F' S B] [Algebra.FormallyUnramified F' B]
    [Algebra.EssFiniteType F' B] (P : Ideal A) [P.IsPrime] :
    P.ramificationIdx F' * Field.finInsepDegree F' P.ResidueField = finrank S E := by
  have : Algebra.IsPushout F S F' B := .symm ‹_›
  have : Algebra.IsPushout F E F' A := .symm ‹_›
  -- The map `S → E` makes `A` an algebra over `B`, and `A` is `B ⊗[S] E`.
  let := ((algebraMap E A).comp (algebraMap S E)).toAlgebra
  have : IsScalarTower S E A := .of_algebraMap_eq' rfl
  have : IsScalarTower F S A := .to₁₂₄ F S E A
  let g : B →ₐ[F'] A := Algebra.IsPushout.lift F' (IsScalarTower.toAlgHom F S A)
  let := g.toRingHom.toAlgebra
  have : IsScalarTower F' B A := .of_algebraMap_eq' g.comp_algebraMap.symm
  have : IsScalarTower S B A := .of_algebraMap_eq fun x ↦
    (Algebra.IsPushout.lift_algebraMap (R' := F') (IsScalarTower.toAlgHom F S A) x).symm
  have : IsScalarTower F B A := .to₁₃₄ F F' B A
  have : Algebra.IsPushout S B E A := .symm ((Algebra.IsPushout.comp_iff F S F' B).1 ‹_›)
  have : Module.Flat B A := .isBaseChange S B E A (Algebra.IsPushout.out (R := S) (R' := E))
  -- The residue field of `B` at the prime `q` below `P` is separable over `F'`.
  let q := P.under B
  have : Algebra.FormallyUnramified F' q.ResidueField := .comp F' (Localization.AtPrime q) _
  have : Algebra.EssFiniteType F' q.ResidueField := .comp F' B _
  have : Algebra.IsSeparable F' q.ResidueField := Algebra.FormallyUnramified.isSeparable _ _
  -- The fibre of `A` at `q` is `κ(q) ⊗[B] A = κ(q) ⊗[S] E`.
  let := Algebra.TensorProduct.rightAlgebra (R := B) (A := q.ResidueField) (B := A)
  let := ((algebraMap A (q.Fiber A)).comp (algebraMap E A)).toAlgebra
  have : IsScalarTower E A (q.Fiber A) := .of_algebraMap_eq' rfl
  have : IsScalarTower S A (q.Fiber A) := .to₁₃₄ S B A _
  have : IsScalarTower S E (q.Fiber A) := .to₁₂₄ S E A _
  have : Algebra.IsPushout S q.ResidueField E (q.Fiber A) :=
    (Algebra.IsPushout.comp_iff S B E A).2 inferInstance
  let r : q.primesOver A := ⟨P, ‹_›, inferInstance⟩
  rw [ramificationIdx_tower q P, ramificationIdx_eq_one q F', one_mul,
    ← q.ramificationIdx_primesOverOrderIsoFiber r,
    Field.finInsepDegree_eq_of_equiv F' _ _ (q.primesOverResidueFieldFiberAlgEquiv F' r)]
  exact ramificationIdx_mul_finInsepDegree_of_isPurelyInseparable (S := S) (E := E) _

variable (F E) in
/-- **Multiplicities of a base change and inseparable degrees.** Let `E / F` be a finite field
extension, let `F' / F` be any field extension, and let `A` be `F' ⊗[F] E`, or any other pushout of
`F'` and `E` over `F`. For every prime `P` of `A`, `e(P) · [κ(P) : F']_i = [E : F]_i`, where `e(P)`
is the ramification index of `P` over `F'`, that is, the length of the local ring `A_P`
(`Ideal.ramificationIdx_eq_length_of_field`). -/
theorem ramificationIdx_mul_finInsepDegree_residueField [FiniteDimensional F E] (P : Ideal A)
    [P.IsPrime] :
    P.ramificationIdx F' * Field.finInsepDegree F' P.ResidueField = Field.finInsepDegree F E := by
  let S := separableClosure F E
  have : IsPurelyInseparable S E := separableClosure.isPurelyInseparable F E
  have : Algebra.FormallyUnramified F S := .of_isSeparable F S
  let := Algebra.TensorProduct.rightAlgebra (R := F) (A := F') (B := S)
  -- `[E : F]_i` is by definition the degree of `E` over the separable closure of `F` in it.
  exact ramificationIdx_mul_finInsepDegree_of_formallyUnramified (F := F)
    (B := TensorProduct F F' S) P

include F E in
/-- If `E / F` is finite separable, then the local rings of `F' ⊗[F] E` have length one, for every
field extension `F' / F`. -/
theorem ramificationIdx_eq_one_of_isPushout_of_isSeparable [FiniteDimensional F E]
    [Algebra.IsSeparable F E] (P : Ideal A) [P.IsPrime] : P.ramificationIdx F' = 1 :=
  Nat.eq_one_of_mul_eq_one_right <|
    (P.ramificationIdx_mul_finInsepDegree_residueField F E (F' := F')).trans
      (Algebra.IsSeparable.finInsepDegree_eq F E)

end Ideal
