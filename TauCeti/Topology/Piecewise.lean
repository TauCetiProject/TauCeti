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
-/

public section

open Filter Function Set Topology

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
