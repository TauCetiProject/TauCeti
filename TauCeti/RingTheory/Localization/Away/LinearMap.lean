/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Module
import TauCeti.Algebra.Module.LocalizedModule.BaseChange
import TauCeti.Algebra.Module.Torsion.IsomorphismCriterion

/-!
# Linear maps and localization away from an element

This file extends linear maps to localizations away from an element, and recovers an isomorphism
from its reduction and its localization.

Let `f : A → B` be a homomorphism of commutative semirings, `s ∈ A`, and `σ : B → A` an additive map
which is `A`-linear through `f`, for instance an `A`-linear retraction of `f`. Then
`b / f(s) ^ n ↦ σ(b) / s ^ n` is a well-defined additive map `B[1/f(s)] → A[1/s]`, linear through
`A[1/s] → B[1/f(s)]`.

Now let `R` be a commutative ring, `π ∈ R`, and `A` a localization of `R` away from `π`, such as
`Localization.Away π`. A linear map `f : M → N` of `R`-modules has two shadows: its reduction
`f.lTensor (R ⧸ (π)) : R ⧸ (π) ⊗ M → R ⧸ (π) ⊗ N` modulo `π`, and its localization
`f.lTensor A : A ⊗ M → A ⊗ N` away from `π`. If `π` is regular on `M` and on `N`, then `f` is an
isomorphism as soon as its reduction is injective and its localization is an isomorphism. No
finiteness or completeness hypothesis is needed.

Regularity of `π` holds for flat modules when `π` is a nonzerodivisor of `R`, for instance a
nonzero element of a domain. This gives the lemma of Fargues and Scholze: a map of flat
`ℤ_ℓ`-modules that is injective modulo `ℓ` and an isomorphism after inverting `ℓ` is an
isomorphism. In geometric Satake it compares the coordinate ring of an integral model of a group
with that of another integral model having the same generic fibre.

Neither test can be dropped. Multiplication by a nonunit `π` on `R` becomes an isomorphism after
inverting `π` but vanishes modulo `π`; the inclusion `ℤ_ℓ → ℚ_ℓ` of flat `ℤ_ℓ`-modules is also an
isomorphism after inverting `ℓ`, but is not surjective, and its reduction modulo `ℓ` is not
injective. Both are checked in `TauCeti.Examples.RingTheory.Localization.Away.LinearMap`.

## Main results

* `RingHom.exists_addMonoidHom_awayMap_mul`: an additive map `B → A` which is `A`-linear
  through `f : A → B` extends to an `A[1/s]`-linear map `B[1/f(s)] → A[1/s]`.
* `LinearMap.bijective_of_injective_lTensor_quotient_of_bijective_lTensor_away`: if `π` is regular
  on `M` and `N`, `f.lTensor (R ⧸ (π))` is injective and `f.lTensor A` is bijective, then `f` is
  bijective; `LinearMap.bijective_iff_injective_lTensor_quotient_and_bijective_lTensor_away` is
  the resulting characterisation.
* `LinearMap.bijective_of_injective_lTensor_quotient_of_bijective_lTensor_away_of_flat`: the same
  for flat modules and a nonzerodivisor `π`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Lemma VI.11.3.
-/

public section

namespace RingHom

/-- **Linear maps extend to localizations away from an element.** Let `f : A → B` be a homomorphism
of commutative semirings and `σ : B → A` an additive map with `σ (f a * b) = a * σ b`. Then `σ`
extends to an additive map `B[1/f(s)] → A[1/s]` which is `A[1/s]`-linear through the localization
`A[1/s] → B[1/f(s)]` of `f`. -/
theorem exists_addMonoidHom_awayMap_mul {A B : Type*} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) (s : A) (S S' : Type*) [CommSemiring S] [CommSemiring S']
    [Algebra A S] [Algebra B S']
    [IsLocalization.Away s S] [IsLocalization.Away (f s) S'] (σ : B →+ A)
    (hσ : ∀ a b, σ (f a * b) = a * σ b) :
    ∃ G : S' →+ S, (∀ b, G (algebraMap B S' b) = algebraMap A S (σ b)) ∧
      ∀ x y, G (IsLocalization.Away.map S S' f s x * y) = x * G y := by
  let _ : Algebra A B := f.toAlgebra
  let _ : Algebra A S' := ((algebraMap B S').comp f).toAlgebra
  let _ : Algebra S S' := (IsLocalization.Away.map S S' f s).toAlgebra
  have : IsScalarTower A B S' := .of_algebraMap_eq fun a ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  have : IsScalarTower A S S' := .of_algebraMap_eq fun a ↦ by
    simp [RingHom.algebraMap_toAlgebra, IsLocalization.Away.map]
  have : IsLocalization (Algebra.algebraMapSubmonoid B (.powers s)) S' := by
    rwa [Algebra.algebraMapSubmonoid_powers, RingHom.algebraMap_toAlgebra]
  let g : B →ₗ[A] A :=
    { σ with map_smul' := fun a b ↦ by simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra, hσ] }
  let G : S' →ₗ[S] S := IsLocalizedModule.mapExtendScalars (.powers s)
    (IsScalarTower.toAlgHom A B S').toLinearMap (Algebra.linearMap A S) S g
  refine ⟨G, fun b ↦ ?_, fun x y ↦ ?_⟩
  · simpa [G, g] using IsLocalizedModule.map_apply (.powers s)
      (IsScalarTower.toAlgHom A B S').toLinearMap (Algebra.linearMap A S) g b
  · simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using G.map_smul x y

end RingHom

open Function TensorProduct

namespace LinearMap

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {π : R} [IsLocalization.Away π A] {f : M →ₗ[R] N}

variable (A) in
/-- **Integral recovery of an isomorphism.** Let `π` be regular on `M` and on `N`. If the reduction
`R ⧸ (π) ⊗ M → R ⧸ (π) ⊗ N` of `f` is injective and its localization `A ⊗ M → A ⊗ N` away from
`π` is bijective, then `f` is bijective. -/
theorem bijective_of_injective_lTensor_quotient_of_bijective_lTensor_away
    (hM : IsSMulRegular M π) (hN : IsSMulRegular N π)
    (h₀ : Injective (f.lTensor (R ⧸ Ideal.span {π}))) (h₁ : Bijective (f.lTensor A)) :
    Bijective f := by
  rw [← baseChange_eq_lTensor, ← coe_restrictScalars R,
    IsLocalization.restrictScalars_baseChange_eq_map (.powers π) A f] at h₁
  refine (TauCeti.bijective_iff_injective_quotSMulTop_map _ _ hM hN h₁).2 ?_
  -- Reduction modulo `π` is `f.lTensor (R ⧸ (π))` up to the isomorphisms `equivQuotTensor`.
  have h := congr(⇑$(QuotSMulTop.equivQuotTensor_naturality π f))
  simp only [coe_comp, LinearEquiv.coe_toLinearMap] at h
  exact (QuotSMulTop.equivQuotTensor π N).injective.of_comp_iff _ |>.mp
    (h ▸ h₀.comp (QuotSMulTop.equivQuotTensor π M).injective)

variable (A) in
/-- For `π` regular on `M` and on `N`, a linear map `f : M → N` is bijective exactly when its
reduction modulo `π` is injective and its localization away from `π` is bijective. -/
theorem bijective_iff_injective_lTensor_quotient_and_bijective_lTensor_away
    (hM : IsSMulRegular M π) (hN : IsSMulRegular N π) :
    Bijective f ↔ Injective (f.lTensor (R ⧸ Ideal.span {π})) ∧ Bijective (f.lTensor A) := by
  refine ⟨fun hf ↦ ?_, fun h ↦ bijective_of_injective_lTensor_quotient_of_bijective_lTensor_away
    A hM hN h.1 h.2⟩
  let e := LinearEquiv.ofBijective f hf
  exact ⟨(e.lTensor (R ⧸ Ideal.span {π})).injective, (e.lTensor A).bijective⟩

variable (A) in
/-- **Integral recovery for flat modules** (Fargues–Scholze, Lemma VI.11.3). Let `π` be a
nonzerodivisor of `R`, for instance a nonzero element of a domain, and let `f : M → N` be a linear
map of flat `R`-modules. If the reduction of `f` modulo `π` is injective and its localization away
from `π` is bijective, then `f` is bijective. -/
theorem bijective_of_injective_lTensor_quotient_of_bijective_lTensor_away_of_flat
    [Module.Flat R M] [Module.Flat R N] (hπ : π ∈ nonZeroDivisors R)
    (h₀ : Injective (f.lTensor (R ⧸ Ideal.span {π}))) (h₁ : Bijective (f.lTensor A)) :
    Bijective f :=
  bijective_of_injective_lTensor_quotient_of_bijective_lTensor_away A
    (Module.Flat.isSMulRegular_of_nonZeroDivisors hπ)
    (Module.Flat.isSMulRegular_of_nonZeroDivisors hπ) h₀ h₁

end LinearMap
