/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.RingTheory.IntegralOrder.Discriminant.ReducedTrace
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.TensorProduct.Pi
import TauCeti.Algebra.Matrix.BaseChange
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.DiscreteValuationRing.Etale
import TauCeti.RingTheory.IntegralOrder.BaseChange
import TauCeti.RingTheory.IntegralOrder.Discriminant.SemisimpleFiber

/-!
# Orders over the `p`-adic integers at the primes not dividing the discriminant

Let `Λ` be an order in a finite-dimensional semisimple `ℚ`-algebra `B`, and `p` a prime not dividing
its reduced trace discriminant. Then `ℤ_p ⊗ Λ` is a finite product of matrix algebras `M_{n_i}(S_i)`
over discrete valuation rings `S_i` which are finite étale over `ℤ_p`
(`TauCeti.IntegralOrder.IsOrder.exists_algEquiv_pi_matrix_isDiscreteValuationRing`). Equivalently,
there are finite unramified extensions `L_i` of `ℚ_p`, with rings of integers `𝒪_i`, such that
`ℤ_p ⊗ Λ ≃ ∏ M_{n_i}(𝒪_i)`, compatibly with an isomorphism `ℚ_p ⊗ B ≃ ∏ M_{n_i}(L_i)`
(`TauCeti.IntegralOrder.IsOrder.exists_algEquiv_pi_matrix_integralClosure`).

Here unramified means that `𝒪_i`, the integral closure of `ℤ_p` in `L_i`, is étale over `ℤ_p`.

## References

* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, Proposition 1.1.1.17.
* I. Reiner, *Maximal Orders*, §25.
-/

public section

open IsLocalRing
open scoped nonZeroDivisors TensorProduct

namespace TauCeti.IntegralOrder.IsOrder

universe v

section BaseChange

variable {R F A K B : Type*} [CommRing R] [Field F] [Algebra R F] [IsFractionRing R F] [CommRing A]
  [Algebra R A] [Field K] [Algebra A K] [IsFractionRing A K] [Algebra F K]
  [Algebra R K] [IsScalarTower R A K] [IsScalarTower R F K] [Ring B] [Algebra F B] [Algebra R B]
  [IsScalarTower R F B] {Λ : Subalgebra R B}

/-- A presentation of `A ⊗[R] Λ` as a product of matrix algebras over the integral closures of `A`
in algebraic extensions `L i` of its fraction field `K` extends to a presentation of `K ⊗[F] B` as
the product of the matrix algebras over the `L i`. -/
theorem exists_algEquiv_pi_matrix_of_integralClosure (hΛ : IsOrder F Λ) {ι : Type*} [Finite ι]
    {n : ι → ℕ} {L : ι → Type*}
    [∀ i, Field (L i)] [∀ i, Algebra K (L i)] [∀ i, Algebra A (L i)]
    [∀ i, IsScalarTower A K (L i)] [∀ i, Algebra.IsAlgebraic K (L i)]
    (e : A ⊗[R] Λ ≃ₐ[A] ∀ i, Matrix (Fin (n i)) (Fin (n i)) (integralClosure A (L i))) :
    ∃ e' : K ⊗[F] B ≃ₐ[K] ∀ i, Matrix (Fin (n i)) (Fin (n i)) (L i),
      ∀ (x : Λ) (i : ι), e' (1 ⊗ₜ (x : B)) i =
        (e (1 ⊗ₜ x) i).map (algebraMap (integralClosure A (L i)) (L i)) := by
  classical
  have := Fintype.ofFinite ι
  have : IsDomain A := (IsFractionRing.isDomain_iff_isField (K := K)).2 (Field.toIsField K)
  have (i : ι) : Algebra.IsPushout A K (integralClosure A (L i)) (L i) := by
    have := IsIntegralClosure.isLocalization A K (L i) (integralClosure A (L i))
    exact (Algebra.isPushout_of_isLocalization A⁰ K (integralClosure A (L i)) (L i)).symm
  let E : K ⊗[A] (∀ i, Matrix (Fin (n i)) (Fin (n i)) (integralClosure A (L i))) ≃ₐ[K]
      ∀ i, Matrix (Fin (n i)) (Fin (n i)) (L i) :=
    (Algebra.TensorProduct.piRight A K K _).trans <| AlgEquiv.piCongrRight fun i ↦
      (Algebra.matrixCoeffBaseChangeAlgEquiv A K (Fin (n i)) (integralClosure A (L i))).trans
        (Algebra.IsPushout.equiv A K (integralClosure A (L i)) (L i)).mapMatrix
  refine ⟨((hΛ.baseChangeAlgEquiv K).symm.trans
    (Algebra.TensorProduct.baseChangeTowerAlgEquiv R A Λ K).symm).trans
      ((Algebra.TensorProduct.congr .refl e).trans E), fun x i ↦ ?_⟩
  have hx : (hΛ.baseChangeAlgEquiv K).symm (1 ⊗ₜ (x : B)) = 1 ⊗ₜ x := by
    rw [AlgEquiv.symm_apply_eq, baseChangeAlgEquiv_tmul]
  ext j k
  simp [hx, E, Algebra.IsPushout.equiv_tmul]

end BaseChange

section Int

variable {B : Type v} [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B] [IsSemisimpleRing B]
  {Λ : Subalgebra ℤ B}

/-- **An order at a prime not dividing its discriminant.** Let `p` be a prime not dividing the
reduced trace discriminant of an order `Λ` in a finite-dimensional semisimple `ℚ`-algebra. Then
`ℤ_p ⊗ Λ` is a finite product of matrix algebras over discrete valuation rings `S i`, which are
finite étale over `ℤ_p` and have uniformizer `p`. -/
theorem exists_algEquiv_pi_matrix_isDiscreteValuationRing (hΛ : IsOrder ℚ Λ) (p : ℕ)
    [Fact p.Prime] (h : ¬ (p : ℤ) ∣ hΛ.discr) :
    ∃ (r : ℕ) (n : Fin r → ℕ) (S : Fin r → Type v) (_ : ∀ i, CommRing (S i))
      (_ : ∀ i, IsDomain (S i)) (_ : ∀ i, Algebra ℤ_[p] (S i)),
      (∀ i, NeZero (n i)) ∧ (∀ i, IsDiscreteValuationRing (S i)) ∧
        (∀ i, Module.Finite ℤ_[p] (S i)) ∧ (∀ i, Algebra.Etale ℤ_[p] (S i)) ∧
        (∀ i, Irreducible (p : S i)) ∧
        Nonempty (ℤ_[p] ⊗[ℤ] Λ ≃ₐ[ℤ_[p]] ∀ i, Matrix (Fin (n i)) (Fin (n i)) (S i)) := by
  have hsurj : Function.Surjective (algebraMap ℤ (ResidueField ℤ_[p])) := fun y ↦ by
    obtain ⟨x, rfl⟩ := residue_surjective y
    refine ⟨x.zmodRepr, ?_⟩
    have := (residue_eq_zero_iff _).mpr x.zmodRepr_spec.2
    rw [map_sub, sub_eq_zero, map_natCast] at this
    rw [this, map_natCast]
  have hker : RingHom.ker (algebraMap ℤ (ResidueField ℤ_[p])) = Ideal.span {(p : ℤ)} := by
    ext x
    rw [RingHom.mem_ker, eq_intCast, CharP.intCast_eq_zero_iff _ p, Ideal.mem_span_singleton]
  obtain ⟨r, n, S, _, _, hn, _, _, _, he⟩ :=
    hΛ.exists_algEquiv_pi_matrix_etale_of_not_discrIdeal_le ℤ_[p] hsurj <| by
      rwa [hker, hΛ.discrIdeal_eq_span_discr, Ideal.span_singleton_le_span_singleton]
  have key (i : Fin r) := by
    have : Module.Free ℤ_[p] (S i) := Module.free_of_flat_of_isLocalRing
    exact IsDiscreteValuationRing.exists_isDiscreteValuationRing_of_etale (R := ℤ_[p]) (S := S i)
  choose hdom hdvr hirr using key
  refine ⟨r, n, S, inferInstance, hdom, inferInstance, hn, hdvr, inferInstance, inferInstance,
    fun i ↦ ?_, he⟩
  simpa using hirr i p PadicInt.irreducible_p

/-- **An order at a prime not dividing its discriminant is a product of matrix algebras over the
integers of unramified extensions.** Let `p` be a prime not dividing the reduced trace discriminant
of an order `Λ` in a finite-dimensional semisimple `ℚ`-algebra `B`. There are finite extensions
`L i` of `ℚ_p` whose rings of integers, the integral closures of `ℤ_p`, are étale over `ℤ_p`, an
isomorphism of `ℤ_p ⊗ Λ` with a product of matrix algebras over these rings of integers, and a
compatible isomorphism of `ℚ_p ⊗ B` with the product of the matrix algebras over the fields
`L i`. -/
theorem exists_algEquiv_pi_matrix_integralClosure (hΛ : IsOrder ℚ Λ) (p : ℕ) [Fact p.Prime]
    (h : ¬ (p : ℤ) ∣ hΛ.discr) :
    ∃ (r : ℕ) (n : Fin r → ℕ) (L : Fin r → Type v) (_ : ∀ i, Field (L i))
      (_ : ∀ i, Algebra ℚ_[p] (L i)) (_ : ∀ i, Algebra ℤ_[p] (L i))
      (_ : ∀ i, IsScalarTower ℤ_[p] ℚ_[p] (L i)),
      (∀ i, NeZero (n i)) ∧ (∀ i, FiniteDimensional ℚ_[p] (L i)) ∧
        (∀ i, Algebra.Etale ℤ_[p] (integralClosure ℤ_[p] (L i))) ∧
        ∃ (e : ℤ_[p] ⊗[ℤ] Λ ≃ₐ[ℤ_[p]]
            ∀ i, Matrix (Fin (n i)) (Fin (n i)) (integralClosure ℤ_[p] (L i)))
          (e' : ℚ_[p] ⊗[ℚ] B ≃ₐ[ℚ_[p]] ∀ i, Matrix (Fin (n i)) (Fin (n i)) (L i)),
          ∀ (x : Λ) (i : Fin r), e' (1 ⊗ₜ (x : B)) i =
            (e (1 ⊗ₜ x) i).map (algebraMap (integralClosure ℤ_[p] (L i)) (L i)) := by
  obtain ⟨r, n, S, _, _, _, hn, _, _, _, _, ⟨e⟩⟩ :=
    hΛ.exists_algEquiv_pi_matrix_isDiscreteValuationRing p h
  have key (i : Fin r) : ∃ (L : Type v) (_ : Field L) (_ : Algebra ℚ_[p] L) (_ : Algebra ℤ_[p] L)
      (_ : IsScalarTower ℤ_[p] ℚ_[p] L), FiniteDimensional ℚ_[p] L ∧
        Nonempty (S i ≃ₐ[ℤ_[p]] integralClosure ℤ_[p] L) := by
    have : Module.Free ℤ_[p] (S i) := Module.free_of_flat_of_isLocalRing
    let L := FractionRing (S i)
    let : Algebra ℚ_[p] L := (IsFractionRing.lift (K := ℚ_[p])
      (FaithfulSMul.algebraMap_injective ℤ_[p] L)).toAlgebra
    have : IsScalarTower ℤ_[p] ℚ_[p] L := .of_algebraMap_eq fun x ↦
      (IsFractionRing.lift_algebraMap _ x).symm
    have : IsIntegralClosure (S i) ℤ_[p] L := inferInstance
    have : Algebra.IsAlgebraic ℤ_[p] L := .trans ℤ_[p] (S i) L
    have : Algebra.IsAlgebraic ℚ_[p] L := (IsFractionRing.comap_isAlgebraic_iff (A := ℤ_[p])).mp ‹_›
    have := IsIntegralClosure.isLocalization ℤ_[p] ℚ_[p] L (S i)
    exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance,
      .of_isLocalization ℤ_[p] (S i) ℤ_[p]⁰,
      ⟨IsIntegralClosure.equiv ℤ_[p] (S i) L (integralClosure ℤ_[p] L)⟩⟩
  choose L _ _ _ _ hL f using key
  have hint (i : Fin r) : Algebra.Etale ℤ_[p] (integralClosure ℤ_[p] (L i)) := .of_equiv (f i).some
  let e₀ : ℤ_[p] ⊗[ℤ] Λ ≃ₐ[ℤ_[p]]
      ∀ i, Matrix (Fin (n i)) (Fin (n i)) (integralClosure ℤ_[p] (L i)) :=
    e.trans (AlgEquiv.piCongrRight fun i ↦ (f i).some.mapMatrix)
  exact ⟨r, n, L, inferInstance, inferInstance, inferInstance, inferInstance, hn, hL, hint, e₀,
    hΛ.exists_algEquiv_pi_matrix_of_integralClosure e₀⟩

end Int

end TauCeti.IntegralOrder.IsOrder
