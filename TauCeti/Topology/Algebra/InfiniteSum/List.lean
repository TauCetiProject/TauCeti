/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Sums over sets of words split by their first letter

A set of words that is a finite disjoint union of sets `j :: t j`, one for each first letter `j`,
carries an `ℝ≥0∞`-valued sum that splits as a finite sum over the letters. This is the step that
splits sums over the vertices of a plane tree at the children of its root.

## Main results

* `TauCeti.tsum_biUnion_image_cons`: a sum over `⋃ j ∈ s, (j :: ·) '' t j` is the sum over
  `j ∈ s` of the sums over `t j`.
-/

public section

open scoped ENNReal

namespace TauCeti

/-- A sum over a finite union of sets of words, the `j`-th prefixed by the letter `j`, splits as a
sum over the letters `j`. -/
theorem tsum_biUnion_image_cons {α : Type*} (f : List α → ℝ≥0∞) (s : Finset α)
    (t : α → Set (List α)) :
    ∑' x : ⋃ j ∈ s, (j :: ·) '' t j, f x = ∑ j ∈ s, ∑' u : t j, f (j :: u) := by
  rw [← Finset.set_biUnion_coe, tsum_biUnion,
    Finset.tsum_subtype' s fun j ↦ ∑' x : (j :: ·) '' t j, f x]
  · exact Finset.sum_congr rfl fun j _ ↦ tsum_image f List.cons_injective.injOn
  · intro i _ j _ hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨v, -, rfl⟩ ⟨w, -, hw⟩
    exact hij (List.cons_eq_cons.1 hw).1.symm

end TauCeti
