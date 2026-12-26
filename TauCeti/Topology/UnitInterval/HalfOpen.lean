/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval

/-!
# The half-open interval in the unit interval

The reversal `t ↦ 1 - t` identifies the half-open interval `[0, 1)` of `ℝ` with the unit interval
without its end point `0`. This turns a parametrization by `[0, 1]` with the end `0` removed into
one by `[0, 1)`.

## Main declarations

* `unitInterval.icoHomeomorphNeZero`: the homeomorphism `t ↦ 1 - t` from `Set.Ico (0 : ℝ) 1` onto
  the nonzero points of the unit interval.
* `unitInterval.coe_icoHomeomorphNeZero`, `unitInterval.coe_icoHomeomorphNeZero_symm`: the values of
  this homeomorphism and of its inverse.
-/

public section

open Set
open scoped unitInterval

namespace unitInterval

/-- The homeomorphism `t ↦ 1 - t` from the half-open interval `[0, 1)` of `ℝ` onto the nonzero
points of the unit interval. -/
def icoHomeomorphNeZero : Ico (0 : ℝ) 1 ≃ₜ {t : I // t ≠ 0} where
  toFun t := ⟨σ ⟨t, Ico_subset_Icc_self t.property⟩, fun h ↦
    t.property.2.ne (congrArg Subtype.val (symm_eq_zero.1 h))⟩
  invFun t := ⟨σ t.val, (σ t.val).property.1,
    sub_lt_self _ (unitInterval.pos_iff_ne_zero.2 t.property)⟩
  left_inv t := by ext; simp
  right_inv t := by ext; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The value of `unitInterval.icoHomeomorphNeZero t` is `1 - t`. -/
@[simp]
theorem coe_icoHomeomorphNeZero (t : Ico (0 : ℝ) 1) :
    ((icoHomeomorphNeZero t : I) : ℝ) = 1 - t :=
  (rfl)

/-- The value of `unitInterval.icoHomeomorphNeZero.symm t` is `1 - t`. -/
@[simp]
theorem coe_icoHomeomorphNeZero_symm (t : {t : I // t ≠ 0}) :
    (icoHomeomorphNeZero.symm t : ℝ) = 1 - (t : I) :=
  (rfl)

end unitInterval
