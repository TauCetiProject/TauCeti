/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import TauCeti.Data.EReal.Module
import TauCeti.Topology.Instances.ENNReal.Dense

/-!
# Continuity of real affine maps on the extended reals

Addition and multiplication on `EReal` are only continuous away from the indeterminate forms
`⊤ + ⊥` and `0 * ±⊤`, so Mathlib states their continuity pointwise
(`EReal.continuousAt_add`, `EReal.continuousAt_mul`). A real summand or a nonzero real factor
never produces such a form, and the factor `0` gives the constant `0`, so translating and scaling
by a real number are continuous on all of `EReal`. So an affine bound for a continuous function on
`[0, ∞]` need only be checked at the positive real numbers.

## Main results

* `EReal.continuous_coe_mul`: `x ↦ r * x` is continuous for a real `r`.
* `EReal.continuous_add_coe`: `x ↦ x + s` is continuous for a real `s`.
* `EReal.continuous_coe_sub`: `x ↦ s - x` is continuous for a real `s`.
* `EReal.continuous_coe_sub_const` allows an extended-real subtrahend when the varying
  term is real.
* `EReal.instContinuousConstSMulNNReal`: the action of a nonnegative real number is continuous.
* `Continuous.le_coe_add_coe_mul_sub`: a real affine bound for a continuous function
  `[0, ∞] → [-∞, ∞]` which holds on `(0, ∞)` holds on `[0, ∞]`.
* `EReal.coe_mul_iInf_add_coe_of_neg`: for a negative real `c` and a real `d`, the map
  `x ↦ c * x + d` sends an infimum to the supremum of the images.
-/

public section

open scoped ENNReal NNReal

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

/-- The action of a nonnegative real number on `EReal` is continuous. -/
instance instContinuousConstSMulNNReal : ContinuousConstSMul ℝ≥0 EReal where
  continuous_const_smul c := by
    simpa only [nnreal_smul_def] using continuous_coe_mul c

/-- Adding a real number is continuous on `EReal`. -/
theorem continuous_add_coe (s : ℝ) : Continuous fun x : EReal ↦ x + s :=
  continuous_iff_continuousAt.2 fun _ ↦
    ContinuousAt.comp (f := fun y : EReal ↦ (y, (s : EReal)))
      (g := fun p : EReal × EReal ↦ p.1 + p.2)
      (continuousAt_add (.inr (coe_ne_bot _)) (.inr (coe_ne_top _)))
      (continuousAt_id.prodMk continuousAt_const)

/-- Subtracting from a real number is continuous on `EReal`. -/
theorem continuous_coe_sub (s : ℝ) : Continuous fun x : EReal ↦ (s : EReal) - x := by
  simp_rw [sub_eq_add_neg, add_comm (s : EReal)]
  exact (continuous_add_coe s).comp continuous_neg

/-- Subtracting a fixed extended real from a real variable is continuous, including when
the subtrahend is infinite. -/
theorem continuous_coe_sub_const (a : EReal) : Continuous fun x : ℝ ↦ (x : EReal) - a := by
  simp_rw [sub_eq_add_neg]
  exact continuous_iff_continuousAt.2 fun _ ↦
    ContinuousAt.comp (f := fun x : ℝ ↦ ((x : EReal), -a))
      (continuousAt_add (.inl (coe_ne_top _)) (.inl (coe_ne_bot _)))
      (continuous_coe_real_ereal.prodMk continuous_const).continuousAt

/-- For a negative real `c` and a real `d`, the map `x ↦ c * x + d` sends an infimum to the
supremum of the images, including the empty infimum `⊤`, which it sends to `⊥`: the map is
antitone and continuous. -/
theorem coe_mul_iInf_add_coe_of_neg {ι : Sort*} {c : ℝ} (hc : c < 0) (d : ℝ) (f : ι → EReal) :
    (c : EReal) * (⨅ i, f i) + d = ⨆ i, ((c : EReal) * f i + d) := by
  have hanti : Antitone fun x : EReal ↦ (c : EReal) * x + d := fun x y hxy ↦ add_le_add_left (by
    simpa only [mul_comm] using mul_le_mul_of_nonpos_right hxy (EReal.coe_nonpos.2 hc.le)) _
  exact hanti.map_iInf_of_continuousAt
    ((continuous_add_coe d).comp (continuous_coe_mul c)).continuousAt
    (by simp only [Function.comp_apply, EReal.coe_mul_top_of_neg hc, EReal.bot_add])

end EReal

/-- If a continuous function `f : [0, ∞] → [-∞, ∞]` is at most the real affine function
`x ↦ a + d (x - y)` on `(0, ∞)`, then it is so on `[0, ∞]`. -/
theorem Continuous.le_coe_add_coe_mul_sub {f : ℝ≥0∞ → EReal} (hf : Continuous f) {a d y : ℝ}
    (h : ∀ x : ℝ, 0 < x → f (ENNReal.ofReal x) ≤ ((a + d * (x - y) : ℝ) : EReal)) (x : ℝ≥0∞) :
    f x ≤ a + d * ((x : EReal) - y) := by
  have hcont : Continuous fun x : ℝ≥0∞ ↦ (a : EReal) + d * ((x : EReal) - y) := by
    simp only [sub_eq_add_neg, ← EReal.coe_neg, add_comm (a : EReal)]
    exact (EReal.continuous_add_coe a).comp <| (EReal.continuous_coe_mul d).comp <|
      (EReal.continuous_add_coe (-y)).comp continuous_coe_ennreal_ereal
  refine le_on_closure (s := ENNReal.ofReal '' Set.Ioi 0) ?_ hf.continuousOn
    hcont.continuousOn (ENNReal.dense_image_ofReal_Ioi x)
  rintro _ ⟨x, hx, rfl⟩
  rw [EReal.coe_ennreal_ofReal, max_eq_left (le_of_lt hx)]
  exact_mod_cast h x hx
