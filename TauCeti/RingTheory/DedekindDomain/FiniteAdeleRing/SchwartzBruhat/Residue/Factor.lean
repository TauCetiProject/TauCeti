/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Residue
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue.Level

/-!
# Refining the modulus of a residue function on a finite adelic box

Suppose `M ≤ N` are ideals in a Dedekind domain. Pull a function of residues modulo `N`
back along reduction modulo `N` from residues modulo `M`. When lifting the result to the
finite adeles, one may enlarge the set of places `S` to `S ∪ T` provided no new place
divides `N`. The lift gains just the indicator of integrality at `T`.

## Attribution

This generalizes the box identity in `New.modDatum_factor` in
`grh/src/Lib/Weil/DualPair/KernelLaws.lean` of https://github.com/lsernau/grh-lean at
commit `72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing

namespace TauCeti

variable {R K ι : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Finite ι] {M N : Ideal R} {S T : Set (HeightOneSpectrum R)}

/-- Suppose `T` and `S` agree at every prime dividing `N`. For a point in both boxes,
reducing its residue modulo `M` at `T` to a residue modulo `N` gives its residue at `S`
modulo `N`. -/
theorem integralBoxResidue_factor (h : M ≤ N)
    (hST : ∀ v : HeightOneSpectrum R, N ≤ v.asIdeal → (v ∈ T ↔ v ∈ S))
    {x : ι → FiniteAdeleRing R K} (hx : x ∈ integralBox T) (hxS : x ∈ integralBox S) :
    Ideal.Quotient.factor (completedIdeal_mono K h) ∘ integralBoxResidue T M ⟨x, hx⟩ =
      integralBoxResidue S N ⟨x, hxS⟩ := by
  classical
  funext i
  rw [Function.comp_apply, integralBoxResidue_apply, integralBoxResidue_apply,
    Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
  refine mem_completedIdeal_of_forall_integralProj_eq_zero fun v hv ↦ ?_
  rw [map_sub, sub_eq_zero]
  apply Subtype.ext
  simp only [coe_integralProj_apply, projectPlaces_apply, hST v hv]

/-- The lift of the pullback along reduction from `M` to `N`, with the box enlarged by
places away from `N`, is the original lift times the indicator of the additional box. -/
theorem integralBoxResidueLift_factor (h : M ≤ N)
    (hST : ∀ v : HeightOneSpectrum R, N ≤ v.asIdeal → v ∈ T → v ∈ S)
    (Ψ : (ι → integralAdeles R K ⧸ completedIdeal K N) → ℂ) :
    integralBoxResidueLift (S ∪ T) M
        (fun x ↦ Ψ (Ideal.Quotient.factor (completedIdeal_mono K h) ∘ x)) =
      integralBoxResidueLift S N Ψ *
        (integralBox (K := K) (ι := ι) T : Set (ι → FiniteAdeleRing R K)).indicator
          (fun _ ↦ 1) := by
  funext x
  have hmem : x ∈ integralBox (S ∪ T) ↔ x ∈ integralBox S ∧ x ∈ integralBox T := by
    rw [← SetLike.mem_coe, ← coe_integralBox_inter_coe_integralBox, Set.mem_inter_iff,
      SetLike.mem_coe, SetLike.mem_coe]
  rw [Pi.mul_apply]
  by_cases hx : x ∈ integralBox (S ∪ T)
  · obtain ⟨hxS, hxT⟩ := hmem.mp hx
    rw [integralBoxResidueLift_of_mem _ _ _ hx, integralBoxResidueLift_of_mem _ _ _ hxS,
      Set.indicator_of_mem (SetLike.mem_coe.mpr hxT), mul_one]
    exact congrArg Ψ (integralBoxResidue_factor h (fun v hv ↦ or_iff_left_of_imp (hST v hv))
      hx hxS)
  rw [integralBoxResidueLift_of_notMem _ _ _ hx]
  by_cases hxS : x ∈ integralBox S
  · have hxT : x ∉ integralBox T := fun hT ↦ hx (hmem.mpr ⟨hxS, hT⟩)
    rw [Set.indicator_of_notMem (mt SetLike.mem_coe.mp hxT), mul_zero]
  rw [integralBoxResidueLift_of_notMem _ _ _ hxS, zero_mul]

end TauCeti
