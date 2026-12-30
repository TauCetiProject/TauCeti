/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.NhdsSet

/-!
# Neighbourhoods of closed balls

In a pseudometric space a closed ball is a neighbourhood of every concentric closed ball of smaller
radius (`TauCeti.closedBall_mem_nhdsSet_closedBall`). Functions vanishing off a closed ball can
therefore be approximated by functions supported in any larger concentric closed ball.
-/

public section

open Metric Filter Topology

namespace TauCeti

/-- A closed ball is a neighbourhood of every concentric closed ball of smaller radius. -/
theorem closedBall_mem_nhdsSet_closedBall {X : Type*} [PseudoMetricSpace X] (c : X) {r r' : ℝ}
    (h : r < r') : closedBall c r' ∈ 𝓝ˢ (closedBall c r) :=
  mem_of_superset (isOpen_ball.mem_nhdsSet.2 (closedBall_subset_ball h)) ball_subset_closedBall

end TauCeti
