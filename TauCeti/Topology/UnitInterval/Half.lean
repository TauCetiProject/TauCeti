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
`ProbabilityTheory.bernoulliMeasure` and `ProbabilityTheory.binomial`. This file records that the
inclusion `unitInterval.toNNReal` sends it to `2⁻¹`, identifies the literal point
`⟨1 / 2, _⟩` with it, and makes Mathlib's `unitInterval.symm_half` (the reversal `σ` fixes it) a
simp lemma.

## Main declarations

* `unitInterval.toNNReal_half`: the value of `unitInterval.half` in `ℝ≥0`.
* `unitInterval.mk_one_div_two_eq_half`: the point `⟨1 / 2, _⟩` of `I` is `unitInterval.half`.
-/

public section

open scoped unitInterval NNReal

namespace unitInterval

/-- The inclusion of the unit interval into `ℝ≥0` sends `unitInterval.half` to `2⁻¹`. -/
@[simp]
theorem toNNReal_half : toNNReal half = 2⁻¹ := by
  ext
  simp

/-- The point `1 / 2` of the unit interval, written with an explicit membership proof, is
`unitInterval.half`. -/
theorem mk_one_div_two_eq_half {h : (1 / 2 : ℝ) ∈ I} : (⟨1 / 2, h⟩ : I) = half :=
  Subtype.ext coe_half.symm

attribute [simp] symm_half

end unitInterval
