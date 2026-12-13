/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order

/-!
# Continuity of set membership away from the frontier

Boolean-valued membership in a set is continuous at every point outside the set's frontier: the
point has a neighborhood throughout which membership is constant.
-/

public section

open Filter

namespace Set

open scoped Classical in
/-- Boolean-valued membership in `A` is continuous at every point off its frontier. -/
theorem continuousAt_ite_mem_of_notMem_frontier {S : Type*} [TopologicalSpace S]
    (A : Set S) {x : S} (hx : x ∉ frontier A) :
    ContinuousAt (fun y => if y ∈ A then true else false) x := by
  classical
  by_cases hxA : x ∈ A
  · have hi : x ∈ interior A := (mem_interior_iff_notMem_frontier hxA).mpr hx
    apply (continuousAt_const : ContinuousAt (fun _ : S => true) x).congr
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy
    simp [hy]
  · have hi : x ∈ interior Aᶜ :=
      (mem_interior_iff_notMem_frontier hxA).mpr (by simpa using hx)
    apply (continuousAt_const : ContinuousAt (fun _ : S => false) x).congr
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy
    have hyA : y ∉ A := hy
    simp [hyA]

end Set
