/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Interiors of closed intervals

In a densely ordered linear order, the interior of `[a, b]` can be larger than `(a, b)` when `a`
is a least element or `b` is a greatest element. It is still empty exactly when `(a, b)` is,
unless the order is a single point.

## Main results

* `Set.interior_Icc_eq_empty_iff`: the interior of `[a, b]` is empty if and only if `b ≤ a`.
-/

public section

namespace Set

/-- In a densely ordered linear order with more than one point, the closed interval `[a, b]` has
empty interior if and only if `b ≤ a`. -/
theorem interior_Icc_eq_empty_iff {α : Type*} [LinearOrder α] [DenselyOrdered α] [Nontrivial α]
    [TopologicalSpace α] [OrderTopology α] {a b : α} : interior (Icc a b) = ∅ ↔ b ≤ a := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← not_lt, ← Ioo_eq_empty_iff, ← subset_empty_iff, ← h]
    exact interior_maximal Ioo_subset_Icc_self isOpen_Ioo
  · exact subset_empty_iff.1 ((interior_mono (Icc_subset_Icc_right h)).trans (by simp))

end Set
