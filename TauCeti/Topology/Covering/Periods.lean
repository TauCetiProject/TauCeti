/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.Basic
public import TauCeti.Algebra.Group.Periods
import Mathlib.Tactic.TypeStar

/-!
# Periods of covering maps

Every translation period of a covering map on an additive group belongs to the fiber over the
image of zero. Thus the period subgroup is discrete (`IsCoveringMap.discreteTopology_periods`).
-/

/-- The translation period subgroup of a covering map is discrete. -/
public theorem IsCoveringMap.discreteTopology_periods {G X : Type*}
    [AddGroup G] [TopologicalSpace G] [TopologicalSpace X] {p : G → X} (hp : IsCoveringMap p) :
    DiscreteTopology (Function.periods p) :=
  DiscreteTopology.of_subset (hp (p 0)).discreteTopology_fiber fun _ h ↦
    (Function.mem_periods.mp h).eq
