/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Closed balls and opposites of ultrametric spaces

In an ultrametric space every closed ball of positive radius is open, so the closed balls of
positive radius form a basis of the topology. The opposite of an ultrametric space, with the
distance of the space, is ultrametric.

## Main results

* `IsUltrametricDist.isTopologicalBasis_closedBall`: the closed balls of positive radius form a
  basis of the topology.
* `MulOpposite.instIsUltrametricDist` and `AddOpposite.instIsUltrametricDist`: the multiplicative
  and the additive opposite of an ultrametric pseudometric space are ultrametric.
-/

public section

open Set Metric

/-- The multiplicative opposite of an ultrametric pseudometric space is ultrametric. -/
@[to_additive /-- The additive opposite of an ultrametric pseudometric space is ultrametric. -/]
instance MulOpposite.instIsUltrametricDist {X : Type*} [PseudoMetricSpace X]
    [IsUltrametricDist X] : IsUltrametricDist Xᵐᵒᵖ :=
  ⟨fun x y z ↦ by simpa only [dist_unop] using dist_triangle_max x.unop y.unop z.unop⟩

namespace IsUltrametricDist

variable {X : Type*} [PseudoMetricSpace X] [IsUltrametricDist X]

/-- In an ultrametric space, the closed balls of positive radius form a basis of the topology. -/
theorem isTopologicalBasis_closedBall :
    TopologicalSpace.IsTopologicalBasis {s : Set X | ∃ x, ∃ r > 0, s = closedBall x r} :=
  TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (by rintro _ ⟨x, r, hr, rfl⟩; exact isOpen_closedBall _ hr.ne') fun x u hx hu ↦ by
      obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 hu x hx
      exact ⟨closedBall x (ε / 2), ⟨x, ε / 2, half_pos hε, rfl⟩,
        mem_closedBall_self (by positivity), (closedBall_subset_ball (half_lt_self hε)).trans hεu⟩

end IsUltrametricDist
