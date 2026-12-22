/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Splitting a sum along a set and its complement

In a complete canonically ordered additive monoid such as `ℝ≥0∞`, every family is summable, so a
sum over the indices `i ≠ j`, for `j ∈ A`, is the sum over the indices `i ≠ j` in `A` plus the
sum over `Aᶜ`, which does not contain `j`.

## Main results

* `TauCeti.tsum_ite_eq_add_tsum_indicator_compl`.
-/

public section

namespace TauCeti

variable {ι α : Type*} [AddCommMonoid α] [CompleteLattice α] [CanonicallyOrderedAdd α]
  [TopologicalSpace α] [SupConvergenceClass α] [T2Space α] [ContinuousAdd α] [DecidableEq ι]

/-- For `j ∈ A`, a sum over the indices `i ≠ j` in a complete canonically ordered additive monoid
splits into the sum over the indices `i ≠ j` in `A` and the sum over `Aᶜ`; the second sum never
meets `j`. -/
theorem tsum_ite_eq_add_tsum_indicator_compl {A : Set ι} {j : ι} (hj : j ∈ A) (f : ι → α) :
    (∑' i, if i = j then 0 else f i) =
      (∑' i, if i = j then 0 else A.indicator f i) + ∑' i, Aᶜ.indicator f i := by
  rw [← tsum_add]
  refine tsum_congr fun i ↦ ?_
  split_ifs with hij
  · rw [zero_add, Set.indicator_of_notMem (Set.notMem_compl_iff.2 (hij ▸ hj))]
  · rw [Set.indicator_self_add_compl_apply]

end TauCeti
