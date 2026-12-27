/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Spaces of continuous maps into Polish spaces are Polish

For a locally compact, second-countable space `X` and a Polish space `Y`, the space `C(X, Y)` with
the compact-open topology is Polish. This applies for instance to the space of paths in a Polish
space.
-/

public section

/-- The space of continuous maps from a locally compact second-countable space to a Polish space,
with the compact-open topology, is Polish. No metric on the codomain is fixed: a complete one is
chosen inside the proof. -/
instance ContinuousMap.instPolishSpace {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [TopologicalSpace Y] [PolishSpace Y] : PolishSpace C(X, Y) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable Y
  infer_instance
