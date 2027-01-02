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
neither `0` nor `1`, that it lies in the open interval `(0, 1)` and that the inclusion
`unitInterval.toNNReal` sends it to `2⁻¹`, and makes Mathlib's `unitInterval.symm_half` (the
reversal `σ` fixes it) a simp lemma.

## Main declarations

* `unitInterval.half_ne_zero` and `unitInterval.half_ne_one`: `unitInterval.half` is neither `0`
  nor `1`.
* `unitInterval.half_mem_Ioo`: `unitInterval.half` lies strictly between `0` and `1`.
* `unitInterval.toNNReal_half`: the value of `unitInterval.half` in `ℝ≥0`.
* `unitInterval.eventually_lt_half` and `unitInterval.eventually_half_lt`: points near `0` lie below
  `1 / 2`, and points near `1` lie above it.
-/

public section

open scoped unitInterval NNReal Topology

namespace unitInterval

/-- The midpoint of the unit interval is not `0`. -/
@[simp]
theorem half_ne_zero : half ≠ 0 := fun h ↦ by simpa using congrArg Subtype.val h

/-- The midpoint of the unit interval is not `1`. -/
@[simp]
theorem half_ne_one : half ≠ 1 := fun h ↦ by simpa using congrArg Subtype.val h

/-- The midpoint of the unit interval lies strictly between its ends. -/
theorem half_mem_Ioo : half ∈ Set.Ioo (0 : I) 1 := by
  constructor <;> rw [← Subtype.coe_lt_coe] <;> norm_num

/-- The inclusion of the unit interval into `ℝ≥0` sends `unitInterval.half` to `2⁻¹`. -/
@[simp]
theorem toNNReal_half : toNNReal half = 2⁻¹ := by
  ext
  simp

attribute [simp] symm_half

/-- The points of the unit interval near `0` lie below `1 / 2`. -/
theorem eventually_lt_half : ∀ᶠ t : I in 𝓝 0, (t : ℝ) < 1 / 2 :=
  continuous_subtypeVal.continuousAt.eventually_lt_const (by norm_num)

/-- The points of the unit interval near `1` lie above `1 / 2`. -/
theorem eventually_half_lt : ∀ᶠ t : I in 𝓝 1, 1 / 2 < (t : ℝ) :=
  continuous_subtypeVal.continuousAt.eventually_const_lt (by norm_num)

end unitInterval
