/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Topology.Order.IntermediateValue

/-!
# A continuous function that crosses a level again and again

Let `f` be a continuous function on a densely ordered conditionally complete linear order. If `f`
is at most `c` at arbitrarily large points and at least `c` at arbitrarily large points, then it
takes the value `c` at arbitrarily large points: `Continuous.frequently_atTop_eq`. In particular
a continuous function on `ℝ` that changes sign at arbitrarily large points has infinitely many
zeros.
-/

public section

open Filter Set

/-- A continuous function that is at most `c` at arbitrarily large points, and at least `c` at
arbitrarily large points, takes the value `c` at arbitrarily large points. -/
theorem Continuous.frequently_atTop_eq {X Y : Type*} [ConditionallyCompleteLinearOrder X]
    [TopologicalSpace X] [OrderTopology X] [DenselyOrdered X] [LinearOrder Y] [TopologicalSpace Y]
    [OrderClosedTopology Y] {f : X → Y} (hf : Continuous f) {c : Y}
    (hle : ∃ᶠ x in atTop, f x ≤ c) (hge : ∃ᶠ x in atTop, c ≤ f x) :
    ∃ᶠ x in atTop, f x = c := by
  have : Nonempty X := hle.exists.nonempty
  refine frequently_atTop.2 fun b ↦ ?_
  obtain ⟨x, hbx, hx⟩ := frequently_atTop.1 hle b
  obtain ⟨y, hby, hy⟩ := frequently_atTop.1 hge b
  obtain ⟨z, hz, hfz⟩ :=
    intermediate_value_uIcc hf.continuousOn (Icc_subset_uIcc (mem_Icc.2 ⟨hx, hy⟩))
  exact ⟨z, (le_inf hbx hby).trans hz.1, hfz⟩
