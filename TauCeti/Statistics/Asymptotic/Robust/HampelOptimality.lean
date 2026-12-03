/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Statistics.Estimation.HuberScore
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PositivePart
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Hampel's optimality of the Huber score

Let `Φ` be the standard Gaussian law, `k ≥ 0`, `ψₖ` the Huber score and `a = 2Φ(k) - 1`. Among
scores `φ` with `∫ x φ(x) dΦ(x) = 1` and `|φ| ≤ k / a`, the normalized Huber score `ψₖ / a`
minimizes `∫ φ² dΦ`, and every minimizer agrees with it `Φ`-almost everywhere. Equivalently,
`ψₖ` minimizes the asymptotic variance among location M-estimators with gross-error sensitivity at
most `k / a` at the normal model (van der Vaart, *Asymptotic Statistics*, Example 5.29,
pp. 59–60).

The proof minimizes the Lagrangian `φ² - 2 x φ / a` pointwise under the constraint
`|φ| ≤ k / a`: its minimizer is `ψₖ / a`, the nearest point of `[-k / a, k / a]` to `x / a`, and
the excess over the minimum is at least `(φ - ψₖ / a)²`.

## Main results

* `TauCeti.integral_mul_huberScore_gaussianReal`: `∫ x ψₖ(x) dΦ(x) = 2Φ(k) - 1` for `k ≥ 0`.
* `TauCeti.integral_sq_huberScore_div_le_of_abs_le`: the same optimality and uniqueness at every
  finite measure `μ` on `ℝ`, with `a = ∫ x ψₖ(x) dμ(x)`.
* `TauCeti.integral_sq_huberScore_le_of_abs_le`: Hampel's optimality of the Huber score, with
  almost-everywhere uniqueness of the minimizer.

The computation of `∫ x ψₖ dΦ` and the inequality are adapted from the user's project `lean-CKSD`
(`https://github.com/bjbraams/lean-CKSD`), file `CKSD/Asymptotics/Robustness.lean`
(`integral_mul_huberScore_gaussianReal`, `integral_huberScore_sq_le`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

/-- For `k ≥ 0` and the standard Gaussian law `Φ`, `∫ x ψₖ(x) dΦ(x) = 2Φ(k) - 1`, where `ψₖ` is
the Huber score. -/
theorem integral_mul_huberScore_gaussianReal {k : ℝ} (hk : 0 ≤ k) :
    ∫ x, x * huberScore k x ∂gaussianReal 0 1 = 2 * cdf (gaussianReal 0 1) k - 1 := by
  have hsplit (x : ℝ) : x * huberScore k x =
      x ^ 2 - x * max (x - k) 0 - (-x) * max (-x - k) 0 := by
    rw [huberScore_def]
    rcases le_total x (-k) with h | h
    · rw [min_eq_right (by linarith), max_eq_left h, max_eq_right (by linarith),
        max_eq_left (by linarith)]
      ring
    rcases le_total x k with h' | h'
    · rw [min_eq_right h', max_eq_right h, max_eq_right (by linarith),
        max_eq_right (by linarith)]
      ring
    · rw [min_eq_left h', max_eq_right (by linarith), max_eq_left (by linarith),
        max_eq_right (by linarith)]
      ring
  have h2 := TauCeti.integrable_pow_gaussianReal 0 1 2
  have hA := Probability.integrable_mul_max_sub_gaussianReal 0 1 k
  have hmap : (gaussianReal 0 1).map (fun x ↦ -x) = gaussianReal 0 1 := by
    simp [gaussianReal_map_neg]
  have hB : Integrable (fun x ↦ (-x) * max (-x - k) 0) (gaussianReal 0 1) := by
    rw [← hmap] at hA
    exact (integrable_map_measure (g := fun x ↦ x * max (x - k) 0) (f := fun x : ℝ ↦ -x)
      (by fun_prop) (by fun_prop)).1 hA
  have hBint : ∫ x, (-x) * max (-x - k) 0 ∂gaussianReal 0 1 =
      ∫ x, x * max (x - k) 0 ∂gaussianReal 0 1 := by
    conv_rhs => rw [← hmap]
    rw [integral_map (by fun_prop) (by fun_prop)]
  simp_rw [hsplit]
  rw [integral_sub (f := fun x ↦ x ^ 2 - x * max (x - k) 0)
    (g := fun x ↦ -x * max (-x - k) 0) (h2.sub hA) hB, integral_sub h2 hA, hBint,
    Probability.integral_mul_max_sub_gaussianReal, Probability.integral_sq_gaussianReal,
    cdf_eq_real, ← compl_Iic, measureReal_compl measurableSet_Iic]
  simp only [NNReal.coe_one, sq, zero_mul, add_zero, probReal_univ]
  ring

/-- The pointwise Lagrangian inequality behind Hampel's optimality: for `a ≥ 0` and `|y| ≤ k / a`,
with `ψ = ψₖ(x) / a`, `y² ≥ ψ² + 2 (x y - x ψ) / a + (y - ψ)²`. -/
theorem sq_huberScore_div_add_le {k a y : ℝ} (ha : 0 ≤ a) (hy : |y| ≤ k / a) (x : ℝ) :
    (huberScore k x / a) ^ 2 + 2 / a * (x * y - x * (huberScore k x / a)) +
      (y - huberScore k x / a) ^ 2 ≤ y ^ 2 := by
  rcases ha.eq_or_lt with rfl | ha
  · simp_all
  have hay : |a * y| ≤ k := by
    rw [abs_mul, abs_of_pos ha]
    exact (le_div_iff₀' ha).1 hy
  have key := huberScore_sub_mul_sub_self_nonneg hay x
  have hid : y ^ 2 - ((huberScore k x / a) ^ 2 + 2 / a * (x * y - x * (huberScore k x / a)) +
      (y - huberScore k x / a) ^ 2) =
      2 * ((a * y - huberScore k x) * (huberScore k x - x)) / a ^ 2 := by
    field_simp
    ring
  have : 0 ≤ 2 * ((a * y - huberScore k x) * (huberScore k x - x)) / a ^ 2 := by positivity
  linarith

/-- **Hampel's optimality of the Huber score at a general model.** Let `μ` be a finite measure on
`ℝ` and `a ≥ 0` with `∫ x ψₖ(x) dμ(x) = a`. For every `φ` with `∫ x φ(x) dμ(x) = 1` and
`|φ| ≤ k / a` `μ`-almost everywhere, `∫ (ψₖ / a)² dμ ≤ ∫ φ² dμ`, and equality forces
`φ = ψₖ / a` `μ`-almost everywhere. At `a = 0` no `φ` satisfies the hypotheses. -/
theorem integral_sq_huberScore_div_le_of_abs_le {μ : Measure ℝ} [IsFiniteMeasure μ] {k a : ℝ}
    (ha : 0 ≤ a) (hψ : ∫ x, x * huberScore k x ∂μ = a) {φ : ℝ → ℝ}
    (h1 : ∫ x, x * φ x ∂μ = 1) (hb : ∀ᵐ x ∂μ, |φ x| ≤ k / a) :
    ∫ x, (huberScore k x / a) ^ 2 ∂μ ≤ ∫ x, φ x ^ 2 ∂μ ∧
      (∫ x, φ x ^ 2 ∂μ = ∫ x, (huberScore k x / a) ^ 2 ∂μ →
        φ =ᵐ[μ] fun x ↦ huberScore k x / a) := by
  have hint {f : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0) (h : ∫ x, f x ∂μ = c) : Integrable f μ := by
    by_contra hf
    exact hc (h ▸ integral_undef hf)
  have hxφ := hint one_ne_zero h1
  rcases ha.eq_or_lt with rfl | ha
  · refine absurd h1 ?_
    rw [integral_congr_ae (hb.mono fun x hx ↦ by simp_all : ∀ᵐ x ∂μ, x * φ x = 0), integral_zero]
    exact zero_ne_one
  have hφm : AEStronglyMeasurable φ μ := by
    refine ((aestronglyMeasurable_const (b := φ 0)).piecewise
      (measurableSet_singleton (0 : ℝ)).nullMeasurableSet
      (measurable_inv.aestronglyMeasurable.mul hxφ.aestronglyMeasurable).restrict).congr
      (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x = 0 <;> simp [Set.piecewise, hx]
  have hk : 0 ≤ k := by
    have : (ae μ).NeBot := ae_neBot.2 (by rintro rfl; simp at h1)
    obtain ⟨x, hx⟩ := hb.exists
    exact (mul_nonneg ((abs_nonneg _).trans hx) ha.le).trans_eq (div_mul_cancel₀ k ha.ne')
  set ψ : ℝ → ℝ := fun x ↦ huberScore k x / a
  have hψb (x : ℝ) : |ψ x| ≤ k / a := by
    simp only [ψ, abs_div, abs_of_pos ha]
    exact div_le_div_of_nonneg_right (abs_huberScore_le hk x) ha.le
  have hφ2 : Integrable (fun x ↦ φ x ^ 2) μ := Integrable.of_bound (hφm.pow 2) ((k / a) ^ 2)
    (hb.mono fun x hx ↦ by simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have hψ2 : Integrable (fun x ↦ ψ x ^ 2) μ := Integrable.of_bound (by fun_prop) ((k / a) ^ 2)
    (ae_of_all _ fun x ↦ by simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (hψb x) 2)
  have hxψ1 : ∫ x, x * ψ x ∂μ = 1 := by
    simp only [ψ, mul_div_assoc']
    rw [integral_div, hψ, div_self ha.ne']
  have hxψ := hint one_ne_zero hxψ1
  set L : ℝ → ℝ := fun x ↦ ψ x ^ 2 + 2 / a * (x * φ x - x * ψ x)
  have hL : Integrable L μ := hψ2.add ((hxφ.sub hxψ).const_mul _)
  have hLint : ∫ x, L x ∂μ = ∫ x, ψ x ^ 2 ∂μ := by
    simp only [L]
    rw [integral_add (f := fun x ↦ ψ x ^ 2) (g := fun x ↦ 2 / a * (x * φ x - x * ψ x)) hψ2
      ((hxφ.sub hxψ).const_mul _), integral_const_mul,
      integral_sub hxφ hxψ, h1, hxψ1, sub_self, mul_zero, add_zero]
  have hpt : ∀ᵐ x ∂μ, L x + (φ x - ψ x) ^ 2 ≤ φ x ^ 2 :=
    hb.mono fun x hx ↦ sq_huberScore_div_add_le ha.le hx x
  have hle : ∀ᵐ x ∂μ, L x ≤ φ x ^ 2 := hpt.mono fun x hx ↦ by linarith [sq_nonneg (φ x - ψ x)]
  refine ⟨hLint ▸ integral_mono_ae hL hφ2 hle, fun heq ↦ ?_⟩
  have hzero : (fun x ↦ φ x ^ 2 - L x) =ᵐ[μ] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae (hle.mono fun x hx ↦ ?_) (hφ2.sub hL)).1 ?_
    · simpa using hx
    · simp only [Pi.sub_apply]
      rw [integral_sub hφ2 hL, hLint, heq, sub_self]
  filter_upwards [hpt, hzero] with x hx hx0
  have hsq : (φ x - ψ x) ^ 2 = 0 :=
    le_antisymm (by simp only [Pi.zero_apply] at hx0; linarith) (sq_nonneg _)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq)

/-- **Hampel's optimality of the Huber score.** Let `Φ` be the standard Gaussian law, `k ≥ 0` and
`a = 2Φ(k) - 1`. For every `φ` with `∫ x φ(x) dΦ(x) = 1` and `|φ| ≤ k / a` `Φ`-almost
everywhere, `∫ (ψₖ / a)² dΦ ≤ ∫ φ² dΦ`, and equality forces `φ = ψₖ / a` `Φ`-almost everywhere.
At `k = 0` no `φ` satisfies the hypotheses. -/
theorem integral_sq_huberScore_le_of_abs_le (k : ℝ) (hk : 0 ≤ k) (φ : ℝ → ℝ)
    (h1 : ∫ x, x * φ x ∂gaussianReal 0 1 = 1)
    (hb : ∀ᵐ x ∂gaussianReal 0 1, |φ x| ≤ k / (2 * cdf (gaussianReal 0 1) k - 1)) :
    ∫ x, (huberScore k x / (2 * cdf (gaussianReal 0 1) k - 1)) ^ 2 ∂gaussianReal 0 1 ≤
        ∫ x, φ x ^ 2 ∂gaussianReal 0 1 ∧
      (∫ x, φ x ^ 2 ∂gaussianReal 0 1 =
          ∫ x, (huberScore k x / (2 * cdf (gaussianReal 0 1) k - 1)) ^ 2 ∂gaussianReal 0 1 →
        φ =ᵐ[gaussianReal 0 1] fun x ↦ huberScore k x / (2 * cdf (gaussianReal 0 1) k - 1)) := by
  refine integral_sq_huberScore_div_le_of_abs_le ?_ (integral_mul_huberScore_gaussianReal hk) h1 hb
  linarith [monotone_cdf (gaussianReal 0 1) hk, Probability.cdf_gaussianReal_self 0 one_ne_zero]

end TauCeti
