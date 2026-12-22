/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import TauCeti.Algebra.Module.Rat
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic

/-!
# Restriction to a finite-index subgroup in degree one

Corestriction after restriction gives multiplication by the index up to a coboundary.
When that multiplication is bijective, a primitive for the restricted cocycle therefore
gives a global primitive.

## Main results

* `groupCohomology.IsCocycle₁.isCoboundary₁_of_restrict_of_bijective` detects coboundaries
  by restriction when multiplication by the index is bijective.
* `groupCohomology.IsCocycle₁.isCoboundary₁_of_restrict_of_finiteIndex`
  treats coefficients over any division ring of characteristic zero.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter III, Section 10.
-/

public section

open TauCeti.ContCohomology

namespace groupCohomology

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M] {c : G → M}

/-- Restriction detects coboundaries when multiplication by the index is bijective. -/
theorem IsCocycle₁.isCoboundary₁_of_restrict_of_bijective (hc : IsCocycle₁ c)
    (H : Subgroup G) (h : IsCoboundary₁ (fun g : H => c g))
    (hn : Function.Bijective (fun m : M => H.index • m)) : IsCoboundary₁ c := by
  by_cases h0 : H.index = 0
  · exact ⟨0, fun g ↦ hn.injective (by simp [h0])⟩
  have : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr h0
  let : Fintype (G ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  have hB := cochainsCor1_mem_B1 G M H Quotient.out Quotient.out_eq (mem_B1_iff.2 h)
  rw [cochainsCor1_res G M H _ _ hc,
    AddSubgroup.add_mem_cancel_right _ (d0_mem_B1 (G := G) (M := M) _)] at hB
  obtain ⟨m, hm⟩ := mem_B1_iff.1 hB
  obtain ⟨a, ha⟩ := hn.surjective m
  refine ⟨a, fun g ↦ hn.injective ?_⟩
  dsimp only at ha ⊢
  rw [smul_sub, smul_comm H.index g, ha]
  exact hm g

/-- Restriction to a finite-index subgroup detects coboundaries over
a division ring of characteristic zero. -/
theorem IsCocycle₁.isCoboundary₁_of_restrict_of_finiteIndex (K : Type*)
    [DivisionRing K] [CharZero K] [Module K M] (hc : IsCocycle₁ c)
    (H : Subgroup G) [H.FiniteIndex] (h : IsCoboundary₁ (fun g : H => c g)) :
    IsCoboundary₁ c :=
  hc.isCoboundary₁_of_restrict_of_bijective H h (by
    simpa only [natCast_zsmul] using TauCeti.bijective_zsmul_of_ne_zero K (M := M)
      (Int.natCast_ne_zero.mpr H.index_ne_zero))

end groupCohomology
