/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.GromovHausdorff.Pointed
public import Mathlib.Topology.MetricSpace.Completion

/-!
# Completing a pointed Gromov–Hausdorff limit

A family converges to a pointed space exactly when it converges to the completion of that space,
so a pointed limit may be assumed complete.
-/

public section

open UniformSpace

namespace Filter

variable {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]
  {p : ∀ i, X i} {Y : Type*} [PseudoMetricSpace Y] {q : Y}

/-- Passing to the completion of the limit does not change pointed convergence. -/
@[simp]
theorem pointedGHConverges_completion_iff :
    l.PointedGHConverges X p (Completion Y) (q : Completion Y) ↔
      l.PointedGHConverges X p Y q :=
  (Completion.coe_isometry.pointedGHConverges_iff_of_denseRange Completion.denseRange_coe).symm

end Filter
