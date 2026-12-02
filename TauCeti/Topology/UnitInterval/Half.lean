/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval

/-!
# The midpoint of the unit interval

`unitInterval.half` is the point `1 / 2` of the unit interval `I = Set.Icc (0 : ℝ) 1`, for
instance the parameter of a fair coin in Mathlib's `ProbabilityTheory.bernoulliMeasure` and
`ProbabilityTheory.binomial`. The reversal `σ` fixes it, and the inclusion
`unitInterval.toNNReal` sends it to `2⁻¹`.

## Main declarations

* `unitInterval.half`: the point `1 / 2` of the unit interval.
* `unitInterval.coe_half`, `unitInterval.toNNReal_half`: its values in `ℝ` and in `ℝ≥0`.
* `unitInterval.symm_half`: the reversal `σ` fixes `unitInterval.half`.
-/

public section

open scoped unitInterval NNReal

namespace unitInterval

/-- The midpoint `1 / 2` of the unit interval, for instance the parameter of a fair coin. -/
noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The real value of `unitInterval.half` is `1 / 2`. -/
@[simp]
theorem coe_half : (half : ℝ) = 1 / 2 := (rfl)

/-- The inclusion of the unit interval into `ℝ≥0` sends `unitInterval.half` to `2⁻¹`. -/
@[simp]
theorem toNNReal_half : toNNReal half = 2⁻¹ := by
  ext
  simp

/-- The reversal `σ` fixes the midpoint of the unit interval. -/
@[simp]
theorem symm_half : σ half = half := by
  ext
  norm_num

end unitInterval
