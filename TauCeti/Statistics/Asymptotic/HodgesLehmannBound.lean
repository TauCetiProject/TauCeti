/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# The Hodges–Lehmann bound

Let `f` be a probability density on `ℝ` with finite variance `σ²` and `∫ f² < ∞`. Then
`12 σ² (∫ f²)² ≥ 108 / 125`. When `f` is symmetric about the null value and the usual regularity
conditions hold, the left side is the asymptotic relative efficiency of the Wilcoxon signed-rank
test with respect to the one-sample `t` test, for shifts of `f`; so the Wilcoxon test never loses
more than `13.6 %` in efficiency. That statistical interpretation is not formalized here.

The bound is attained by the parabolic, or Epanechnikov, densities
`x ↦ 3 / (4 a³) (a² - (x - m)²)⁺`.

The proof writes `p` for the parabolic density with the mean `m` of `f` and half-width `a`, and
integrates the pointwise inequality `2 f(x) · 3 / (4 a³) (a² - (x - m)²) ≤ f(x)² + p(x)²`. This
gives `9 / (10 a) ≤ ∫ f² + 3 / (2 a³) σ²` for every `a > 0`. Letting `a` be small shows that
`σ² > 0`, and the choice `a² = 5 σ²` gives the bound.

The variance is written as `∫ x² f - (∫ x f)²`, with two separate integrals over `ℝ`.

## Main results

* `TauCeti.le_twelve_mul_variance_mul_sq_integral_sq`: the Hodges–Lehmann bound.
* `TauCeti.twelve_mul_variance_mul_sq_integral_sq_parabola`: equality for parabolic densities.

## References

* J. L. Hodges and E. L. Lehmann, "The efficiency of some nonparametric competitors of the
  `t`-test", *Annals of Mathematical Statistics* 27 (1956), 324–335.
* E. L. Lehmann, *Elements of Large-Sample Theory*, Springer, 1999, (3.4.17), p. 176.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- The integral over `ℝ` of a function of `x - m` and of the truncated parabola
`(a² - (x - m)²)⁺` that vanishes where the parabola does is an integral over `[-a, a]`. -/
private theorem integral_comp_max_parabola (m : ℝ) {a : ℝ} (ha : 0 ≤ a) (F : ℝ → ℝ → ℝ)
    (h0 : ∀ u, F u 0 = 0) :
    ∫ x, F (x - m) (max (a ^ 2 - (x - m) ^ 2) 0) = ∫ u in (-a)..a, F u (a ^ 2 - u ^ 2) := by
  rw [integral_sub_right_eq_self (fun u ↦ F u (max (a ^ 2 - u ^ 2) 0)) m,
    intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  by_cases hu : u ∈ Icc (-a) a
  · rw [indicator_of_mem hu, max_eq_left (by nlinarith [hu.1, hu.2])]
  · rw [indicator_of_notMem hu, max_eq_right, h0]
    simp only [mem_Icc, ← abs_le, not_le] at hu
    nlinarith [sq_abs u]

/-- The integral of the square of a truncated parabola. -/
private theorem integral_sq_max_parabola (m : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ∫ x, (max (a ^ 2 - (x - m) ^ 2) 0) ^ 2 = 16 / 15 * a ^ 5 := by
  rw [integral_comp_max_parabola m ha (fun _ y ↦ y ^ 2) (by simp)]
  have h (u : ℝ) : (a ^ 2 - u ^ 2) ^ 2 = a ^ 4 - 2 * a ^ 2 * u ^ 2 + u ^ 4 := by ring
  have hc {g : ℝ → ℝ} (hg : Continuous g) : IntervalIntegrable g volume (-a) a :=
    hg.intervalIntegrable _ _
  simp only [h]
  rw [intervalIntegral.integral_add (hc (by fun_prop)) (hc (by fun_prop)),
    intervalIntegral.integral_sub (hc (by fun_prop)) (hc (by fun_prop))]
  simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow,
    smul_eq_mul]
  ring

/-- The Hodges–Lehmann bound before optimization: comparison of a density `f` with the parabolic
density of the same mean and half-width `a`. -/
private theorem nine_div_ten_mul_le {f : ℝ → ℝ} (hf0 : 0 ≤ᵐ[volume] f)
    (hint : ∫ x, f x = 1) (h2 : Integrable (fun x ↦ x ^ 2 * f x))
    (hf2 : Integrable (fun x ↦ f x ^ 2)) {a : ℝ} (ha : 0 < a) :
    9 / (10 * a) ≤ (∫ x, f x ^ 2) +
      3 / (2 * a ^ 3) * ((∫ x, x ^ 2 * f x) - (∫ x, x * f x) ^ 2) := by
  have hf : Integrable f := .of_integral_ne_zero (by simp [hint])
  have h1 : Integrable fun x ↦ x * f x := by
    refine (hf.norm.add h2.norm).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, norm_mul, norm_pow, Real.norm_eq_abs]
    nlinarith [abs_nonneg (f x), sq_nonneg (|x| - 1), abs_nonneg x]
  set m := ∫ x, x * f x with hm
  set c := 3 / (4 * a ^ 3) with hc
  have hc0 : 0 < c := by positivity
  set p : ℝ → ℝ := fun x ↦ max (a ^ 2 - (x - m) ^ 2) 0
  have hp2 : Integrable fun x ↦ p x ^ 2 := .of_integral_ne_zero (by
    rw [integral_sq_max_parabola m ha.le]; positivity)
  -- The linear lower bound for `f²`
  have hA : Integrable fun x ↦ 2 * c * (a ^ 2 - m ^ 2) * f x + 4 * c * m * (x * f x) :=
    (hf.const_mul _).add (h1.const_mul _)
  have hle : ∫ x, (2 * c * (a ^ 2 - m ^ 2) * f x + 4 * c * m * (x * f x) -
      2 * c * (x ^ 2 * f x)) ≤ ∫ x, (f x ^ 2 + c ^ 2 * p x ^ 2) := by
    refine integral_mono_ae (hA.sub (h2.const_mul _)) (hf2.add (hp2.const_mul _)) ?_
    filter_upwards [hf0] with x hx
    have hx' : 0 ≤ f x := hx
    have h : a ^ 2 - (x - m) ^ 2 ≤ p x := le_max_left _ _
    nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hc0.le hx'), sq_nonneg (f x - c * p x)]
  rw [integral_sub hA (h2.const_mul _),
    integral_add (hf.const_mul _) (h1.const_mul _), integral_add hf2 (hp2.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, hint, ← hm,
    integral_sq_max_parabola m ha.le] at hle
  have h3 : 9 / (10 * a) = 2 * c * a ^ 2 - c ^ 2 * (16 / 15 * a ^ 5) := by
    rw [hc]; field_simp; norm_num
  have h4 : 3 / (2 * a ^ 3) = 2 * c := by rw [hc]; field_simp; norm_num
  rw [h3, h4]
  linarith

/-- **The Hodges–Lehmann bound.** For a probability density `f` on `ℝ` with finite variance `σ²`
and with `f²` integrable, `12 σ² (∫ f²)² ≥ 108 / 125`. Measurability of `f` follows from the
hypothesis `∫ f = 1`. -/
theorem le_twelve_mul_variance_mul_sq_integral_sq {f : ℝ → ℝ} (hf0 : 0 ≤ᵐ[volume] f)
    (hint : ∫ x, f x = 1) (h2 : Integrable (fun x ↦ x ^ 2 * f x))
    (hf2 : Integrable (fun x ↦ f x ^ 2)) :
    (108 / 125 : ℝ) ≤ 12 * ((∫ x, x ^ 2 * f x) - (∫ x, x * f x) ^ 2) * (∫ x, f x ^ 2) ^ 2 := by
  have hkey {a : ℝ} (ha : 0 < a) := nine_div_ten_mul_le hf0 hint h2 hf2 ha
  set V := (∫ x, x ^ 2 * f x) - (∫ x, x * f x) ^ 2
  set I := ∫ x, f x ^ 2
  have hI : 0 ≤ I := integral_nonneg fun x ↦ sq_nonneg _
  have hV : 0 < V := by
    by_contra! hV
    -- A small `a` contradicts the bound
    have h := hkey (a := 9 / (10 * (I + 1))) (by positivity)
    have h9 : 9 / (10 * (9 / (10 * (I + 1)))) = I + 1 := by field_simp
    have : 3 / (2 * (9 / (10 * (I + 1))) ^ 3) * V ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hV
    linarith
  -- The optimal choice `a² = 5 V`
  set a := √(5 * V)
  have ha0 : 0 < a := by positivity
  have ha2 : a ^ 2 = 5 * V := Real.sq_sqrt (by positivity)
  have hIa : 3 / (5 * a) ≤ I := by
    have h := hkey ha0
    have h5 : 3 / (2 * a ^ 3) * V = 3 / (10 * a) := by
      rw [show V = a ^ 2 / 5 by linarith]; field_simp; norm_num
    have h6 : 9 / (10 * a) - 3 / (10 * a) = 3 / (5 * a) := by field_simp; norm_num
    linarith
  calc (108 / 125 : ℝ) = 12 * V * (3 / (5 * a)) ^ 2 := by
        rw [div_pow, mul_pow, ha2]; field_simp; norm_num
    _ ≤ 12 * V * I ^ 2 := by gcongr

/-- The integral of a quadratic polynomial in `x - m` against a truncated parabola centred
at `m`. -/
private theorem integral_mul_max_parabola (m : ℝ) {a : ℝ} (ha : 0 ≤ a) (q r s : ℝ) :
    ∫ x, (q + r * (x - m) + s * (x - m) ^ 2) * max (a ^ 2 - (x - m) ^ 2) 0 =
      4 / 3 * q * a ^ 3 + 4 / 15 * s * a ^ 5 := by
  rw [integral_comp_max_parabola m ha (fun u y ↦ (q + r * u + s * u ^ 2) * y) (by simp)]
  have h (u : ℝ) : (q + r * u + s * u ^ 2) * (a ^ 2 - u ^ 2) =
      q * a ^ 2 + r * a ^ 2 * u ^ 1 + (s * a ^ 2 - q) * u ^ 2 - r * u ^ 3 - s * u ^ 4 := by ring
  have hc {g : ℝ → ℝ} (hg : Continuous g) : IntervalIntegrable g volume (-a) a :=
    hg.intervalIntegrable _ _
  simp only [h]
  rw [intervalIntegral.integral_sub (hc (by fun_prop)) (hc (by fun_prop)),
    intervalIntegral.integral_sub (hc (by fun_prop)) (hc (by fun_prop)),
    intervalIntegral.integral_add (hc (by fun_prop)) (hc (by fun_prop)),
    intervalIntegral.integral_add (hc (by fun_prop)) (hc (by fun_prop))]
  simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow,
    smul_eq_mul]
  ring

/-- **Equality in the Hodges–Lehmann bound.** The parabolic function with centre `m` and half-width
`a > 0`, `f(x) = 3 / (4 a³) (a² - (x - m)²)⁺`, has integral `1`, and its variance `σ²` satisfies
`12 σ² (∫ f²)² = 108 / 125`. -/
theorem twelve_mul_variance_mul_sq_integral_sq_parabola (m : ℝ) {a : ℝ} (ha : 0 < a) :
    let f : ℝ → ℝ := fun x ↦ 3 / (4 * a ^ 3) * max (a ^ 2 - (x - m) ^ 2) 0
    (∫ x, f x = 1) ∧
      12 * ((∫ x, x ^ 2 * f x) - (∫ x, x * f x) ^ 2) * (∫ x, f x ^ 2) ^ 2 = 108 / 125 := by
  set c := 3 / (4 * a ^ 3) with hc
  intro f
  have hmom (g : ℝ → ℝ) (q r s : ℝ) (hg : ∀ x, g x = q + r * (x - m) + s * (x - m) ^ 2) :
      ∫ x, g x * f x = c * (4 / 3 * q * a ^ 3 + 4 / 15 * s * a ^ 5) := by
    rw [← integral_mul_max_parabola m ha.le q r s, ← integral_const_mul]
    simp only [hg, f, mul_left_comm]
  have h0 := hmom (fun _ ↦ 1) 1 0 0 (fun x ↦ by ring)
  have h1 := hmom (fun x ↦ x) m 1 0 (fun x ↦ by ring)
  have h2 := hmom (fun x ↦ x ^ 2) (m ^ 2) (2 * m) 1 (fun x ↦ by ring)
  have h3 : ∫ x, f x ^ 2 = c ^ 2 * (16 / 15 * a ^ 5) := by
    simp only [f, mul_pow, integral_const_mul, integral_sq_max_parabola m ha.le]
  simp only [one_mul] at h0
  rw [h0, h1, h2, h3, hc]
  constructor <;> field_simp <;> ring

end TauCeti
