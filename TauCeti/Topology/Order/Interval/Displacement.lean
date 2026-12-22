/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Order.Group

/-!
# Displacing points to the right of interval endpoints

A sufficiently small positive translation preserves strict upper comparisons with a fixed
endpoint and avoids that endpoint. Simultaneously applying this to finitely many coordinates
and endpoints permits sampling half-open rectangles at interior or exterior points.
-/

open Filter Set
open scoped Topology

public section

namespace TauCeti

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
  [TopologicalSpace G] [OrderTopology G]

/-- Small positive translations preserve a strict upper comparison and avoid its endpoint.
In particular equality at the original point becomes a strict lower comparison. -/
theorem eventually_add_lt_iff_and_ne (x a : G) :
    ∀ᶠ t in 𝓝[>] (0 : G), (x + t < a ↔ x < a) ∧ x + t ≠ a := by
  by_cases h : x < a
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr h)] with t ht
    have hxt : x + t < a := add_lt_of_lt_sub_left ht.2
    exact ⟨iff_of_true hxt h, hxt.ne⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ha : a < x + t := by simpa using lt_add_of_le_of_pos (le_of_not_gt h) ht
    exact ⟨iff_of_false (not_lt.mpr ha.le) h, ha.ne'⟩

end TauCeti
