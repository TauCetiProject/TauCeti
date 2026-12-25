/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Continuity of `ℝ≥0∞`-valued functions of two variables

Mathlib's `continuous_of_le_add_edist` deduces the continuity of an `ℝ≥0∞`-valued function from a
Lipschitz bound. This file gives its form for two variables that move separately. It applies to
quantities that satisfy a triangle inequality in each variable, such as the cross distances of a
metric coupling or a distance between spaces with marked points.

## Main result

* `TauCeti.continuous_of_le_edist_add_add_edist`: a function `f x y` that increases by at most the
  sum of the distances by which `x` and `y` move is jointly continuous.
-/

public section

open scoped ENNReal

namespace TauCeti

/-- An `ℝ≥0∞`-valued function of two variables that increases by at most the sum of the distances
by which the two variables move is jointly continuous. -/
theorem continuous_of_le_edist_add_add_edist {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {f : X → Y → ℝ≥0∞}
    (h : ∀ x x' y y', f x y ≤ edist x x' + f x' y' + edist y' y) :
    Continuous fun z : X × Y ↦ f z.1 z.2 := by
  refine continuous_of_le_add_edist 2 ENNReal.ofNat_ne_top fun z z' ↦ ?_
  calc f z.1 z.2 ≤ edist z.1 z'.1 + f z'.1 z'.2 + edist z.2 z'.2 :=
        edist_comm z'.2 z.2 ▸ h _ _ _ _
    _ ≤ edist z z' + f z'.1 z'.2 + edist z z' := by
        rw [Prod.edist_eq]
        gcongr
        exacts [le_max_left _ _, le_max_right _ _]
    _ = f z'.1 z'.2 + 2 * edist z z' := by ring

end TauCeti
