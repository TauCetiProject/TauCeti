/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.ProperSpace
public import TauCeti.Topology.ShrinkingCompactNhds

/-!
# Shrinking closed balls

In a proper pseudometric space, closed balls of positive radius form compact neighborhoods.
-/

public section

open Filter Metric Topology

namespace TauCeti

/-- Closed balls shrink as compact neighborhoods when the radius tends to zero from above. -/
theorem tendsto_closedBall_shrinkingCompactNhds {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    (x : X) : Tendsto (closedBall x) (𝓝[>] (0 : ℝ)) (shrinkingCompactNhds x) := by
  refine tendsto_iff_eventually.2 fun p hp ↦ ?_
  obtain ⟨U, hU, h⟩ := eventually_shrinkingCompactNhds.1 hp
  have hsub := (tendsto_closedBall_smallSets x).eventually (eventually_smallSets_subset.2 hU)
  filter_upwards [hsub.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hs hε
  exact h _ hs (isCompact_closedBall x ε) (closedBall_mem_nhds x hε)

end TauCeti
