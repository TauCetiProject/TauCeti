/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Localization.Defs
import TauCeti.Algebra.Module.LocalizedModule.BaseChange
import TauCeti.Algebra.Module.Torsion.IsomorphismCriterion

/-!
# Recovering an isomorphism from its reduction and its localization

Let `R` be a commutative ring, `π ∈ R`, and `A` a localization of `R` away from `π`, such as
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

* `LinearMap.bijective_of_injective_lTensor_quotient_of_bijective_lTensor_away`: if `π` is regular
  on `M` and `N`, `f.lTensor (R ⧸ (π))` is injective and `f.lTensor A` is bijective, then `f` is
  bijective; `LinearMap.bijective_iff_injective_lTensor_quotient_and_bijective_lTensor_away` is
  the resulting characterisation.
* `LinearMap.bijective_of_injective_lTensor_quotient_of_bijective_lTensor_away_of_flat`: the same
  for flat modules and a nonzerodivisor `π`.
* `LinearMap.injective_lTensor_quotient_of_injective_lTensor`: injectivity of the reduction can be
  tested over an extension of the residue ring, for instance over a geometric point.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Lemma VI.11.3.
-/

public section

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

omit [CommRing A] [Algebra R A] [IsLocalization.Away π A] in
variable (K : Type*) [CommRing K] [Algebra R K] in
/-- Let `f : M → N` be a linear map with `M` flat over `R`, and let `I` be the kernel of `R → K`. If
`f` is injective after extension of scalars to `K`, then it is injective modulo `I`. For instance
`K` is an algebraic closure of the residue field `R ⧸ I`. -/
theorem injective_lTensor_quotient_of_injective_lTensor [Module.Flat R M] {I : Ideal R}
    (hI : RingHom.ker (algebraMap R K) = I) (h : Injective (f.lTensor K)) :
    Injective (f.lTensor (R ⧸ I)) := by
  subst hI
  let j : (R ⧸ RingHom.ker (algebraMap R K)) →ₗ[R] K :=
    (Ideal.kerLiftAlg (Algebra.ofId R K)).toLinearMap
  have hj : Injective j := Ideal.kerLiftAlg_injective (Algebra.ofId R K)
  refine Injective.of_comp (f := j.rTensor N) ?_
  rw [← coe_comp, rTensor_comp_lTensor, ← lTensor_comp_rTensor, coe_comp]
  exact h.comp (Module.Flat.rTensor_preserves_injective_linearMap j hj)

end LinearMap
