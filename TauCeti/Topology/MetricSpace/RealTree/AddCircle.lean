/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import TauCeti.Topology.MetricSpace.RealTree.Basic
import TauCeti.Analysis.Normed.Group.AddCircle

/-!
# The circle fails the four-point condition

A circle of nonzero period, with its arc-length metric, does not satisfy the four-point condition:
it fails at four points a quarter turn apart. Hence, by `TauCeti.IsRealTree.fourPointCondition`,
such a circle is not a real tree, and by `TauCeti.FourPointCondition.of_isometry` it does not embed
isometrically in one.

## Main results

* `AddCircle.not_fourPointCondition`: for `p ≠ 0`, the circle `AddCircle p` does not satisfy the
  four-point condition.
-/

public section

open TauCeti

namespace AddCircle

/-- The circle of period `p ≠ 0` does not satisfy the four-point condition: it fails at the four
points `0, p/2, p/4, 3p/4`, whose three sums of opposite distances are `|p|`, `|p|/2` and `|p|/2`.
For `p = 0` the circle is a copy of `ℝ`, which satisfies the condition. -/
theorem not_fourPointCondition {p : ℝ} (hp : p ≠ 0) : ¬ FourPointCondition (AddCircle p) :=
    fun h ↦ by
  have hpos : 0 < |p| := abs_pos.2 hp
  have hd {x y d : ℝ} (hxy : |x - y| = d) (hdp : d ≤ |p| / 2) : dist (x : AddCircle p) y = d := by
    rw [← hxy, dist_coe_eq_abs_sub_iff hp, hxy]
    exact hdp
  -- a representative of `3p/4` close to `0`
  have h34 : ((3 * p / 4 : ℝ) : AddCircle p) = ((-(p / 4) : ℝ) : AddCircle p) := by
    rw [← coe_add_period p (-(p / 4))]
    congr 1
    ring
  -- opposite points are at distance `|p|/2`, neighbours at distance `|p|/4`
  have h₁ : dist ((0 : ℝ) : AddCircle p) (p / 2 : ℝ) = |p| / 2 := hd (by grind) le_rfl
  have h₂ : dist ((p / 4 : ℝ) : AddCircle p) (3 * p / 4 : ℝ) = |p| / 2 := hd (by grind) le_rfl
  have h₃ : dist ((0 : ℝ) : AddCircle p) (p / 4 : ℝ) = |p| / 4 := hd (by grind) (by linarith)
  have h₄ : dist ((p / 2 : ℝ) : AddCircle p) (3 * p / 4 : ℝ) = |p| / 4 :=
    hd (by grind) (by linarith)
  have h₅ : dist ((0 : ℝ) : AddCircle p) (3 * p / 4 : ℝ) = |p| / 4 :=
    h34 ▸ hd (by grind) (by linarith)
  have h₆ : dist ((p / 2 : ℝ) : AddCircle p) (p / 4 : ℝ) = |p| / 4 := hd (by grind) (by linarith)
  have h4 := h.dist_add_dist_le_max ((0 : ℝ) : AddCircle p) (p / 2 : ℝ) (p / 4 : ℝ) (3 * p / 4 : ℝ)
  rw [h₁, h₂, h₃, h₄, h₅, h₆, max_self] at h4
  linarith

end AddCircle
