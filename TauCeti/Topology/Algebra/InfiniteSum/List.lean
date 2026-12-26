/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Sums over sets of words split by their first or last letter

A set of words that is a finite disjoint union of sets `j :: t j`, one for each first letter `j`,
carries an `ℝ≥0∞`-valued sum that splits as a finite sum over the letters. This is the step that
splits sums over the vertices of a plane tree at the children of its root.

Dually, every nonempty word is uniquely a word followed by one last letter, so an `ℝ≥0∞`-valued
sum over the extensions `u ++ v` of a word `u`, vanishing at `u` itself, is a double sum over the
extensions `u ++ v` and their one-letter extensions `u ++ v ++ [a]`. This is the step that groups
the descendants of a vertex of a tree according to their parents.

## Main results

* `TauCeti.tsum_biUnion_image_cons`: a sum over `⋃ j ∈ s, (j :: ·) '' t j` is the sum over
  `j ∈ s` of the sums over `t j`.
* `TauCeti.tsum_append_eq_tsum_tsum_append_singleton`: a sum over the extensions of `u`, vanishing
  at `u`, is the sum over the extensions of `u` of the sums over their one-letter extensions.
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

/-- A sum over the extensions `u ++ v` of a word `u` of a function vanishing at `u` is the sum over
the extensions `u ++ v` of the sums over their one-letter extensions `u ++ v ++ [a]`. -/
theorem tsum_append_eq_tsum_tsum_append_singleton {α : Type*} (u : List α) {f : List α → ℝ≥0∞}
    (hf : f u = 0) : ∑' v, f (u ++ v) = ∑' v, ∑' a, f (u ++ v ++ [a]) := by
  have hinj : Function.Injective fun p : List α × α ↦ p.1 ++ [p.2] := fun p q h ↦ by
    obtain ⟨h₁, h₂⟩ := List.append_inj' h rfl
    exact Prod.ext h₁ (by simpa using h₂)
  rw [← tsum_prod (f := fun v a ↦ f (u ++ v ++ [a]))]
  simp_rw [List.append_assoc]
  refine (hinj.tsum_eq (f := fun v ↦ f (u ++ v)) fun v hv ↦ ?_).symm
  rcases List.eq_nil_or_concat' v with rfl | ⟨v, a, rfl⟩
  · exact absurd (by simpa using hf) hv
  · exact ⟨(v, a), rfl⟩

end TauCeti
