/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval

/-!
# The midpoint of the unit interval

Mathlib's `unitInterval.half` is the point `1 / 2` of the unit interval
`I = Set.Icc (0 : ℝ) 1`, for instance the parameter of a fair coin in Mathlib's
`ProbabilityTheory.bernoulliMeasure` and `ProbabilityTheory.binomial`. This file records that it is
not `0`, that the inclusion `unitInterval.toNNReal` sends it to `2⁻¹` and that every point of `I` is
at distance at most `1 / 2` from it, and makes Mathlib's `unitInterval.symm_half` (the reversal `σ`
fixes it) a simp lemma.

## Main declarations

* `unitInterval.half_ne_zero`: `unitInterval.half` is not `0`.
* `unitInterval.toNNReal_half`: the value of `unitInterval.half` in `ℝ≥0`.
* `unitInterval.dist_half_le`: every point of `I` is within `1 / 2` of `unitInterval.half`.
-/

public section

open scoped unitInterval NNReal

namespace unitInterval

/-- The midpoint of the unit interval is not `0`. -/
@[simp]
theorem half_ne_zero : half ≠ 0 := fun h ↦ by simpa using congrArg Subtype.val h

/-- The inclusion of the unit interval into `ℝ≥0` sends `unitInterval.half` to `2⁻¹`. -/
@[simp]
theorem toNNReal_half : toNNReal half = 2⁻¹ := by
  ext
  simp

/-- Every point of the unit interval is at distance at most `1 / 2` from the midpoint. -/
theorem dist_half_le (t : I) : dist half t ≤ 1 / 2 := by
  rw [Subtype.dist_eq, Real.dist_eq]
  grind [coe_half]

attribute [simp] symm_half

end unitInterval
