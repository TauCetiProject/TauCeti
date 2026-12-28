/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Piecewise
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Changing a function at one point

If `f` is continuous within `s` at `u`, and `u` is not isolated in `s` (the filter `𝓝[s \ {u}] u`
is nontrivial), then changing the value of `f` at `u` alone to some `c ≠ f u` destroys continuity
within `s` at `u` (`ContinuousWithinAt.not_continuousWithinAt_update`). For `s = Ioi u` this says
that the changed function is not right-continuous at `u`.

For a constant function changed at one point of a T₁ space, a predicate that passes from the
exceptional value to the ordinary one holds on a neighbourhood of every point where it holds
(`Function.eventually_update_const`).
-/

public section

open Filter Function Set Topology

/-- Let a function on a T₁ space take the value `a` except at `u`, where it takes the value `b`.
If `P b` implies `P a` and the value at `x` satisfies `P`, then all nearby values satisfy `P`. -/
theorem Function.eventually_update_const {X Y : Type*} [TopologicalSpace X] [T1Space X]
    {a b : Y} {u : X} (P : Y → Prop) [DecidableEq X] (h : P b → P a) (x : X)
    (hx : P (update (fun _ : X ↦ a) u b x)) :
    ∀ᶠ z in 𝓝 x, P (update (fun _ : X ↦ a) u b z) := by
  rw [← pure_sup_nhdsNE, eventually_sup, eventually_pure]
  refine ⟨hx, ?_⟩
  filter_upwards [update_eventuallyEq_nhdsNE (fun _ ↦ a) u x b] with z hz
  rw [hz]
  rw [update_apply] at hx
  split at hx
  · exact h hx
  · exact hx

variable {X E : Type*} [TopologicalSpace X] [DecidableEq X] [TopologicalSpace E] [T2Space E]
  {f : X → E} {s : Set X} {u : X} {c : E}

/-- **Changing a function at one point.** If `f` is continuous within `s` at a point `u` that is
not isolated in `s`, and `c ≠ f u`, then the function that agrees with `f` except at `u`, where it
is `c`, is not continuous within `s` at `u`. -/
theorem ContinuousWithinAt.not_continuousWithinAt_update [(𝓝[s \ {u}] u).NeBot]
    (hf : ContinuousWithinAt f s u) (hc : c ≠ f u) :
    ¬ ContinuousWithinAt (update f u c) s u := fun hg ↦
  -- Away from `u` the changed function is `f`, so it tends to both `c` and `f u`.
  hc <| tendsto_nhds_unique (continuousWithinAt_update_same.1 hg)
    (hf.tendsto.mono_left (nhdsWithin_mono u sdiff_subset))
