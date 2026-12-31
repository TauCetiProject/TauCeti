/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.Analysis.Convex.Hull
public import TauCeti.Statistics.Learning.Rademacher.Basic
import Mathlib.Analysis.Convex.Jensen

/-!
# Empirical Rademacher complexity of a convex hull

For each choice of signs, evaluation against the signed sample is a linear functional
on the space of real-valued functions. Its supremum is unchanged by taking finite
convex combinations, even for an unbounded or empty class.

## References

* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*,
  second edition, Lemma 7.4.
-/

public section

namespace TauCeti

/-- Taking the convex hull of the range of a class preserves its empirical Rademacher
complexity. No boundedness or finiteness assumption on the class is needed. -/
theorem empiricalRademacherComplexity_convexHull {T Z : Type*} {n : ℕ} (f : T → Z → ℝ)
    (z : Fin n → Z) :
    empiricalRademacherComplexity (fun g : convexHull ℝ (Set.range f) ↦ g.val) z =
      empiricalRademacherComplexity f z := by
  rw [empiricalRademacherComplexity_def, empiricalRademacherComplexity_def]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  apply le_antisymm
  · refine iSup_le fun g ↦ ?_
    let L : (Z → ℝ) →ₗ[ℝ] ℝ :=
      (n : ℝ)⁻¹ • ∑ i, labelSign (σ i) • LinearMap.proj (z i)
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := (L.convexOn convex_univ).exists_ge_of_mem_convexHull
      (Set.subset_univ _) g.property
    refine le_iSup_of_le t (EReal.coe_le_coe_iff.mpr ?_)
    simpa only [L, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply,
      smul_eq_mul] using ht
  · exact iSup_le fun t ↦ le_iSup_of_le
      ⟨f t, subset_convexHull ℝ _ (Set.mem_range_self t)⟩ le_rfl

end TauCeti
