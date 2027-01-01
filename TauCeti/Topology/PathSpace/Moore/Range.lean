/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Moore

/-!
# The range of a Moore path

A Moore path is stopped at its length, so it reaches every point of its range at a time up to its
length. Hence the range of a concatenation is the union of the ranges of the two paths.

## Main results

* `TauCeti.MoorePath.exists_le_length_apply_eq`: a point of the range is reached at a time up to the
  length.
* `TauCeti.MoorePath.range_trans`: the range of a concatenation.
-/

public section

open Set

namespace TauCeti.MoorePath

variable {X : Type*} [TopologicalSpace X]

/-- Every point of the range of a Moore path is its point at some time up to the length. -/
theorem exists_le_length_apply_eq {γ : MoorePath X} {x : X} (hx : x ∈ range γ) :
    ∃ t ≤ γ.length, γ t = x := by
  rw [← γ.image_Icc_length] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  exact ⟨t, ht.2, rfl⟩

/-- **The range of a concatenation of Moore paths** is the union of the ranges. -/
@[simp]
theorem range_trans (γ δ : MoorePath X) (h : γ.target = δ.source) :
    range (γ.trans δ h) = range γ ∪ range δ := by
  refine (range_subset_iff.2 fun t ↦ ?_).antisymm (union_subset (range_subset_iff.2 fun t ↦ ?_)
    (range_subset_iff.2 fun t ↦ ⟨γ.length + t, trans_apply_length_add ..⟩))
  · rw [trans_apply]
    split_ifs
    exacts [.inl (mem_range_self _), .inr (mem_range_self _)]
  · exact ⟨min t γ.length, by rw [trans_apply_of_le _ _ _ (min_le_right _ _), γ.apply_min_length]⟩

end TauCeti.MoorePath
