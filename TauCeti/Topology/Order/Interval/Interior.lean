/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Intervals and interiors

In a densely ordered linear order, the interior of `[a, b]` can be larger than `(a, b)` when `a`
is a least element or `b` is a greatest element. It is still empty exactly when `(a, b)` is,
unless the order is a single point.

The points strictly between two points of an order-connected set `s` are interior to `s`. Hence if
one of the two points is interior to `s`, so is the half-open interval that contains it.

## Main results

* `Set.interior_Icc_eq_empty_iff`: the interior of `[a, b]` is empty if and only if `b ≤ a`.
* `Set.OrdConnected.Ico_subset_interior`, `Set.OrdConnected.Ioc_subset_interior`: the half-open
  interval between an interior point and a point of an order-connected set lies in its interior.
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

namespace OrdConnected

variable {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α] {s : Set α}
  {a b : α}

/-- If `a` is an interior point of an order-connected set `s` and `b ∈ s`, then `[a, b)` lies in the
interior of `s`. -/
theorem Ico_subset_interior (hs : s.OrdConnected) (ha : a ∈ interior s) (hb : b ∈ s) :
    Ico a b ⊆ interior s := fun x hx ↦ by
  rcases hx.1.eq_or_lt with rfl | hax
  · exact ha
  · exact interior_maximal (Ioo_subset_Icc_self.trans (hs.out (interior_subset ha) hb)) isOpen_Ioo
      ⟨hax, hx.2⟩

/-- If `b` is an interior point of an order-connected set `s` and `a ∈ s`, then `(a, b]` lies in the
interior of `s`. -/
theorem Ioc_subset_interior (hs : s.OrdConnected) (ha : a ∈ s) (hb : b ∈ interior s) :
    Ioc a b ⊆ interior s := fun x hx ↦ by
  rcases hx.2.eq_or_lt with rfl | hxb
  · exact hb
  · exact interior_maximal (Ioo_subset_Icc_self.trans (hs.out ha (interior_subset hb))) isOpen_Ioo
      ⟨hx.1, hxb⟩

end OrdConnected

end Set
