/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Continuity of real affine maps on the extended reals

Addition and multiplication on `EReal` are only continuous away from the indeterminate forms
`⊤ + ⊥` and `0 * ±⊤`, so Mathlib states their continuity pointwise
(`EReal.continuousAt_add`, `EReal.continuousAt_mul`). A real summand or a nonzero real factor
never produces such a form, and the factor `0` gives the constant `0`, so translating and scaling
by a real number are continuous on all of `EReal`.

## Main results

* `EReal.continuous_coe_mul`: `x ↦ r * x` is continuous for a real `r`.
* `EReal.continuous_add_coe`: `x ↦ x + s` is continuous for a real `s`.
-/

public section

namespace EReal

/-- Multiplication by a real number is continuous on `EReal`. -/
theorem continuous_coe_mul (r : ℝ) : Continuous fun x : EReal ↦ (r : EReal) * x := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp only [coe_zero, zero_mul]
    exact continuous_const
  exact continuous_iff_continuousAt.2 fun x ↦
    (continuousAt_mul (p := (r, x)) (.inl (coe_ne_zero.2 hr)) (.inl (coe_ne_zero.2 hr))
      (.inl (coe_ne_bot _)) (.inl (coe_ne_top _))).comp
      (continuous_const.prodMk continuous_id).continuousAt

/-- Adding a real number is continuous on `EReal`. -/
theorem continuous_add_coe (s : ℝ) : Continuous fun x : EReal ↦ x + s :=
  continuous_iff_continuousAt.2 fun _ ↦
    ContinuousAt.comp (f := fun y : EReal ↦ (y, (s : EReal)))
      (g := fun p : EReal × EReal ↦ p.1 + p.2)
      (continuousAt_add (.inr (coe_ne_bot _)) (.inr (coe_ne_top _)))
      (continuousAt_id.prodMk continuousAt_const)

end EReal
