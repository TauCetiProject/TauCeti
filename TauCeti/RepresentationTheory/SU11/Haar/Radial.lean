/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# The radial part of the shell measure of `SU(1,1)`

In polar coordinates on both entries of a column, with radii `x, y > 0`, the shell
`0 < ‖z₀‖² - ‖z₁‖² < 1` of `TauCeti/RepresentationTheory/SU11/Haar/Shell.lean` is the region
`0 < x² - y² < 1`, and the normalized column has second radius `q = y / √(x² - y²)`. This file
computes the integral over that region, with the polar weight `x y dx dy`, of a function of `q`:
in the boost parameter `t` with `q = sinh (t / 2)` it is `16⁻¹ ∫ sinh t f (sinh (t / 2)) dt` over
`t > 0`, with the radial density of the Haar measure of `SU(1,1)` in Euler angles. The
substitutions are `s = x² - y²`, then `y = √s q`, then `q = sinh (t / 2)`; each of them is a
theorem for an arbitrary function `f : ℝ → ℝ≥0∞`.

## Main results

* `TauCeti.SU11.lintegral_shell_first_radius`: the substitution `s = x² - y²` in the first radius.
* `TauCeti.SU11.lintegral_shell_second_radius`: the substitution `y = √s q` in the second radius.
* `TauCeti.SU11.lintegral_radius_eq_lintegral_boost`: the substitution `q = sinh (t / 2)`.
* `TauCeti.SU11.lintegral_shell_radii`: the three together.

Adapted from B. Braams, `lean-SFVK`, `SFVK/SU11/Coordinates.lean`
<https://github.com/bjbraams/lean-SFVK>.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.SU11

/-- The substitution `s = x² - y²` in the first radius. -/
theorem lintegral_shell_first_radius (y : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioo y (Real.sqrt (1 + y ^ 2)),
      ENNReal.ofReal x * ENNReal.ofReal y * f (y / Real.sqrt (x ^ 2 - y ^ 2))) =
    ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (y / 2) * f (y / Real.sqrt s) := by
  rcases le_or_gt y 0 with hy | hy
  · simp [ENNReal.ofReal_of_nonpos hy,
      ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hy zero_le_two)]
  have hu : Real.sqrt (1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  have huy : y ≤ Real.sqrt (1 + y ^ 2) := by nlinarith [Real.sqrt_nonneg (1 + y ^ 2)]
  have hmono : StrictMonoOn (fun x : ℝ ↦ x ^ 2 - y ^ 2) (Icc y (Real.sqrt (1 + y ^ 2))) :=
    fun x hx x' hx' hlt ↦
      sub_lt_sub_right ((sq_lt_sq₀ (hy.le.trans hx.1) (hy.le.trans hx'.1)).mpr hlt) _
  have himage : (fun x : ℝ ↦ x ^ 2 - y ^ 2) '' Ioo y (Real.sqrt (1 + y ^ 2)) = Ioo 0 1 := by
    rw [(by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 - y ^ 2).continuousOn.image_Ioo_of_strictMonoOn
      huy hmono, sub_self, hu, add_sub_cancel_right]
  rw [← himage, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo
    (f' := fun x ↦ 2 * x) _ (hmono.monotoneOn.mono Ioo_subset_Icc_self)]
  · refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hprod : ENNReal.ofReal (2 * x) * ENNReal.ofReal (y / 2) =
        ENNReal.ofReal x * ENNReal.ofReal y := by
      rw [← ENNReal.ofReal_mul (by linarith [hx.1]), ← ENNReal.ofReal_mul (by linarith [hx.1])]
      ring_nf
    simp only [← mul_assoc, hprod]
  · intro x _
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      ((hasDerivAt_pow 2 x).sub_const (y ^ 2)).hasDerivWithinAt

/-- The substitution `y = √s q` in the second radius. -/
theorem lintegral_shell_second_radius {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ≥0∞) :
    (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y / 2) * f (y / Real.sqrt s)) =
      ENNReal.ofReal (s / 2) * ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal q * f q := by
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have h := Measure.setLIntegral_comp_add_smul (volume : Measure ℝ)
    (fun q ↦ ENNReal.ofReal (Real.sqrt s * q / 2) * f q) 0 (inv_ne_zero hr.ne') (Ioi 0)
  have hpre : (fun y : ℝ ↦ 0 + (Real.sqrt s)⁻¹ • y) ⁻¹' Ioi 0 = Ioi 0 := by
    simp only [zero_add, smul_eq_mul]
    rw [preimage_const_mul_Ioi₀ _ (inv_pos.2 hr), zero_div]
  have hcancel (y : ℝ) : Real.sqrt s * (0 + (Real.sqrt s)⁻¹ • y) = y := by
    rw [zero_add, smul_eq_mul, mul_inv_cancel_left₀ hr.ne']
  simp only [hpre, hcancel, Module.finrank_self, pow_one, inv_inv, abs_of_pos hr] at h
  have hq (q : ℝ) : ENNReal.ofReal (Real.sqrt s * q / 2) =
      ENNReal.ofReal (Real.sqrt s / 2) * ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_div_right_comm]
  have hconst : ENNReal.ofReal (Real.sqrt s) * ENNReal.ofReal (Real.sqrt s / 2) =
      ENNReal.ofReal (s / 2) := by
    rw [← ENNReal.ofReal_mul hr.le, ← mul_div_assoc, Real.mul_self_sqrt hs.le]
  simp only [zero_add, smul_eq_mul, ← div_eq_inv_mul] at h
  simp only [hq, mul_assoc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  rw [h, ← mul_assoc, hconst]

/-- The substitution `q = sinh (t / 2)` from the normalized radius to the boost parameter. -/
theorem lintegral_radius_eq_lintegral_boost (f : ℝ → ℝ≥0∞) :
    (∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal q * f q) =
      ENNReal.ofReal 4⁻¹ *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.sinh t) * f (Real.sinh (t / 2)) := by
  -- `t ↦ sinh (t / 2)` is the order isomorphism `t ↦ t * 2⁻¹` followed by `sinh`.
  let e : ℝ ≃o ℝ := (OrderIso.mulRight₀ (2⁻¹ : ℝ) (by norm_num)).trans Real.sinhOrderIso
  have he : ⇑e = fun t ↦ Real.sinh (t / 2) := by
    funext t
    simp [e, div_eq_mul_inv]
  have himage : (fun t ↦ Real.sinh (t / 2)) '' Ioi 0 = Ioi 0 := by
    rw [← he, e.image_Ioi]
    simp [e]
  conv_lhs => rw [← himage]
  rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi
    (f' := fun t ↦ Real.cosh (t / 2) / 2) _ (he ▸ e.monotone.monotoneOn _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hs : Real.sinh t = 2 * Real.sinh (t / 2) * Real.cosh (t / 2) := by
      rw [← Real.sinh_two_mul, mul_div_cancel₀ t two_ne_zero]
    have hprod : ENNReal.ofReal (Real.cosh (t / 2) / 2) * ENNReal.ofReal (Real.sinh (t / 2)) =
        ENNReal.ofReal 4⁻¹ * ENNReal.ofReal (Real.sinh t) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num), hs]
      ring_nf
    simp only [← mul_assoc, hprod]
  · intro t _
    simpa only [div_eq_mul_inv, one_mul, mul_comm, id_eq] using
      ((hasDerivAt_id t).div_const 2).sinh.hasDerivWithinAt

/-- The radial part of the shell measure in polar coordinates is `16⁻¹ sinh t dt`. -/
theorem lintegral_shell_radii {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y in Ioi (0 : ℝ), ∫⁻ x in Ioo y (Real.sqrt (1 + y ^ 2)),
      ENNReal.ofReal x * ENNReal.ofReal y * f (y / Real.sqrt (x ^ 2 - y ^ 2))) =
      ENNReal.ofReal 16⁻¹ *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.sinh t) * f (Real.sinh (t / 2)) := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (p.1 / 2) * f (p.1 / Real.sqrt p.2)) := by fun_prop
  have hscale : (∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (s / 2)) = ENNReal.ofReal 4⁻¹ := by
    rw [restrict_Ioo_eq_restrict_Ioc, ← ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous fun s : ℝ ↦ s / 2).intervalIntegrable 0 1).1,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_div, integral_id]
    · norm_num
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact div_nonneg hs.1.le two_pos.le
  calc
    _ = ∫⁻ y in Ioi (0 : ℝ), ∫⁻ s in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (y / 2) * f (y / Real.sqrt s) :=
      setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ lintegral_shell_first_radius y f
    _ = ∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ y in Ioi (0 : ℝ),
        ENNReal.ofReal (y / 2) * f (y / Real.sqrt s) :=
      lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ s in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (s / 2) * ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal q * f q :=
      setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦
        lintegral_shell_second_radius hs.1 f
    _ = _ := by
      rw [lintegral_mul_const'' _ (by fun_prop), hscale, lintegral_radius_eq_lintegral_boost f,
        ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num

end TauCeti.SU11
