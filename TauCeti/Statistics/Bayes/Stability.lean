/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Hellinger.Basic
public import TauCeti.Statistics.Bayes.Posterior
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.Half

/-!
# Hellinger stability of the posterior in the data

For a prior `μ₀` with a Gaussian tail `∫ exp(α ‖u‖²) dμ₀ < ∞` and a potential `Φ(u; y)` that is
bounded below by `M - ε ‖u‖²` and locally Lipschitz in the data with constant `exp(ε ‖u‖² + C)`,
for data in a ball of radius `r`, the posteriors depend locally Lipschitz continuously on the data
in the Hellinger distance: `sqHellinger(μʸ, μʸ') ≤ C(r) ‖y - y'‖²` for `‖y‖, ‖y'‖ < r`.

The posterior has the density `a_y² / ∫ a_y²` with respect to `μ₀`, where
`a_y = exp(-Φ(·; y) / 2)`, so the squared Hellinger distance is at most
`∫ (a_y - a_y')² / √(Z(y) Z(y'))` (`TauCeti.sqHellinger_withDensity_sq_div_le`). The numerator is
at most a constant times `‖y - y'‖² ∫ exp(α ‖u‖²) dμ₀`, by the Lipschitz bound of the exponential
on a half-line, and the evidence `Z(y)` is bounded below on the ball by comparison with `y = 0`.

## Main results

* `TauCeti.bayesPosterior_eq_withDensity_sq`: the posterior has the density `a_y² / ∫ a_y²` with
  respect to the prior, where `a_y = exp(-Φ(·; y) / 2)`.
* `TauCeti.sqHellinger_bayesPosterior_le`: local Lipschitz dependence of the posterior on the data
  in the squared Hellinger distance.

## References

* A. M. Stuart, *Inverse problems: a Bayesian perspective*, Acta Numerica 19 (2010), 451–559,
  Theorem 4.2, p. 501.
* T. J. Sullivan, *Introduction to Uncertainty Quantification*, Springer, 2015, Theorem 6.9,
  p. 103.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

section Density

variable {X Y : Type*} [MeasurableSpace X]

/-- For a measurable potential, the posterior has the density `a_y² / ∫ a_y²` with respect to the
prior, where `a_y = exp(-Φ(·; y) / 2)`; when the evidence is infinite both sides are the zero
measure. -/
theorem bayesPosterior_eq_withDensity_sq {μ₀ : Measure X} {Φ : X → Y → ℝ} {y : Y}
    (hm : Measurable fun u ↦ Φ u y) :
    bayesPosterior μ₀ Φ y = μ₀.withDensity fun u ↦ ENNReal.ofReal
      (Real.exp (-Φ u y / 2) ^ 2 / ∫ u, Real.exp (-Φ u y / 2) ^ 2 ∂μ₀) := by
  simp only [sq, Real.exp_half_mul_exp_half]
  rw [bayesPosterior_eq_tilted (measurable_likelihood hm).aemeasurable, Measure.tilted]

end Density

variable {X Y : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [SeminormedAddCommGroup Y]

/-- Under a lower bound `Φ(u; y) ≥ M - (α / 3) ‖u‖²` and the data-Lipschitz bound with constant
`exp((α / 3) ‖u‖² + K)` on the ball of radius `r > 0`, the evidence `∫ exp(-Φ(u; y)) dμ₀` is
bounded below on the ball by a positive constant, given that `exp(-Φ(·; y))` is integrable for
`y` in the ball. -/
private theorem exists_pos_le_integral_exp_neg [OpensMeasurableSpace X] {μ₀ : Measure X}
    [NeZero μ₀] {α : ℝ} (hα : 0 < α) (hg : Integrable (fun u ↦ Real.exp (α * ‖u‖ ^ 2)) μ₀)
    {Φ : X → Y → ℝ} (hm : ∀ y, Measurable fun u ↦ Φ u y) {r M K : ℝ} (hr : 0 < r)
    (hM : ∀ u y, ‖y‖ < r → M - α / 3 * ‖u‖ ^ 2 ≤ Φ u y)
    (hint : ∀ y, ‖y‖ < r → Integrable (fun u ↦ Real.exp (-Φ u y)) μ₀)
    (hK : ∀ u y₁ y₂, ‖y₁‖ < r → ‖y₂‖ < r →
      |Φ u y₁ - Φ u y₂| ≤ Real.exp (α / 3 * ‖u‖ ^ 2 + K) * ‖y₁ - y₂‖) :
    ∃ L > 0, ∀ y, ‖y‖ < r → L ≤ ∫ u, Real.exp (-Φ u y) ∂μ₀ := by
  have h0 : ‖(0 : Y)‖ < r := by rwa [norm_zero]
  have hmeas : Measurable fun u : X ↦ α / 3 * ‖u‖ ^ 2 + K :=
    ((measurable_norm.pow_const 2).const_mul _).add_const _
  -- Comparison with `y = 0`: `Φ(u; y) ≤ Φ(u; 0) + r exp((α / 3) ‖u‖² + K)`.
  have hcmp (u : X) {y : Y} (hy : ‖y‖ < r) :
      Φ u y ≤ Φ u 0 + r * Real.exp (α / 3 * ‖u‖ ^ 2 + K) := by
    have h := (le_abs_self _).trans (hK u y 0 hy h0)
    rw [sub_zero] at h
    nlinarith [Real.exp_pos (α / 3 * ‖u‖ ^ 2 + K)]
  have hint₀ : Integrable
      (fun u ↦ Real.exp (-(Φ u 0 + r * Real.exp (α / 3 * ‖u‖ ^ 2 + K)))) μ₀ := by
    refine (hg.const_mul (Real.exp (-M))).mono'
      (((hm 0).add (hmeas.exp.const_mul r)).neg.exp).aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [hM u 0 h0, Real.exp_pos (α / 3 * ‖u‖ ^ 2 + K), sq_nonneg ‖u‖]
  exact ⟨_, integral_exp_pos hint₀, fun y hy ↦ integral_mono hint₀ (hint y hy) fun u ↦
    Real.exp_le_exp.2 (neg_le_neg (hcmp u hy))⟩

/-- Under a lower bound `Φ(u; y) ≥ M - (α / 3) ‖u‖²` and the data-Lipschitz bound with constant
`exp((α / 3) ‖u‖² + K)` on the ball of radius `r`, the half-likelihoods `a_y = exp(-Φ(·; y) / 2)`
satisfy `∫ (a_y - a_y')² dμ₀ ≤ e^{2K - M} / 4 · ‖y - y'‖² ∫ exp(α ‖u‖²) dμ₀` on the ball. -/
private theorem integral_sq_exp_neg_half_sub_le {μ₀ : Measure X} {α : ℝ} {Φ : X → Y → ℝ}
    {r M K : ℝ} (hM : ∀ u y, ‖y‖ < r → M - α / 3 * ‖u‖ ^ 2 ≤ Φ u y)
    (hK : ∀ u y₁ y₂, ‖y₁‖ < r → ‖y₂‖ < r →
      |Φ u y₁ - Φ u y₂| ≤ Real.exp (α / 3 * ‖u‖ ^ 2 + K) * ‖y₁ - y₂‖)
    {y y' : Y} (hy : ‖y‖ < r) (hy' : ‖y'‖ < r)
    (hmy : MemLp (fun u ↦ Real.exp (-Φ u y / 2)) 2 μ₀)
    (hmy' : MemLp (fun u ↦ Real.exp (-Φ u y' / 2)) 2 μ₀)
    (hg : Integrable (fun u ↦ Real.exp (α * ‖u‖ ^ 2)) μ₀) :
    ∫ u, (Real.exp (-Φ u y / 2) - Real.exp (-Φ u y' / 2)) ^ 2 ∂μ₀ ≤
      Real.exp (-M + 2 * K) / 4 * ‖y - y'‖ ^ 2 * ∫ u, Real.exp (α * ‖u‖ ^ 2) ∂μ₀ := by
  rw [← integral_const_mul]
  refine integral_mono ((memLp_two_iff_integrable_sq (hmy.sub hmy').aestronglyMeasurable).1
    (hmy.sub hmy')) (hg.const_mul _) fun u ↦ ?_
  set E₁ := Real.exp ((-M + α / 3 * ‖u‖ ^ 2) / 2)
  set E₂ := Real.exp (α / 3 * ‖u‖ ^ 2 + K)
  -- The exponential is `E₁`-Lipschitz below `(-M + (α / 3) ‖u‖²) / 2`.
  have h1 := Real.abs_exp_sub_exp_le (M := (-M + α / 3 * ‖u‖ ^ 2) / 2) (a := -Φ u y / 2)
    (b := -Φ u y' / 2) (by linarith [hM u y hy]) (by linarith [hM u y' hy'])
  have h3 : |Real.exp (-Φ u y / 2) - Real.exp (-Φ u y' / 2)| ≤ E₁ * (E₂ * ‖y - y'‖ / 2) := by
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    rw [show -Φ u y / 2 - -Φ u y' / 2 = -(Φ u y - Φ u y') / 2 by ring, abs_div, abs_neg,
      abs_two]
    linarith [hK u y y' hy hy']
  have hE : E₁ ^ 2 * E₂ ^ 2 = Real.exp (-M + 2 * K) * Real.exp (α * ‖u‖ ^ 2) := by
    simp only [E₁, E₂, sq, ← Real.exp_add]
    congr 1
    ring
  calc (Real.exp (-Φ u y / 2) - Real.exp (-Φ u y' / 2)) ^ 2
      = |Real.exp (-Φ u y / 2) - Real.exp (-Φ u y' / 2)| ^ 2 := (sq_abs _).symm
    _ ≤ (E₁ * (E₂ * ‖y - y'‖ / 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    _ = E₁ ^ 2 * E₂ ^ 2 * ‖y - y'‖ ^ 2 / 4 := by ring
    _ = _ := by rw [hE]; ring

/-- **Local Lipschitz dependence of the posterior on the data.** Let the prior `μ₀` be nonzero
with a Gaussian tail `∫ exp(α ‖u‖²) dμ₀ < ∞` for some `α > 0`, on a space whose open sets are
measurable. Let each `Φ(·; y)` be measurable, and for every `ε > 0` and `r > 0` let
`Φ(u; y) ≥ M - ε ‖u‖²` and `|Φ(u; y₁) - Φ(u; y₂)| ≤ exp(ε ‖u‖² + C) ‖y₁ - y₂‖` for data in the
ball of radius `r`, with constants `M` and `C` depending on `ε` and `r`. Then for every `r` there
is `C(r)` with `sqHellinger(μʸ, μʸ') ≤ C(r) ‖y - y'‖²` for `‖y‖, ‖y'‖ < r`
(Stuart, Theorem 4.2). -/
theorem sqHellinger_bayesPosterior_le [OpensMeasurableSpace X] (μ₀ : Measure X) [NeZero μ₀]
    (hμ₀ : ∃ α > 0, ∫⁻ u, ENNReal.ofReal (Real.exp (α * ‖u‖ ^ 2)) ∂μ₀ ≠ ∞)
    (Φ : X → Y → ℝ) (hm : ∀ y, Measurable fun u ↦ Φ u y)
    (hlow : ∀ ε > 0, ∀ r > 0, ∃ M, ∀ u y, ‖y‖ < r → M - ε * ‖u‖ ^ 2 ≤ Φ u y)
    (hlip : ∀ ε > 0, ∀ r > 0, ∃ C, ∀ u y₁ y₂, ‖y₁‖ < r → ‖y₂‖ < r →
      |Φ u y₁ - Φ u y₂| ≤ Real.exp (ε * ‖u‖ ^ 2 + C) * ‖y₁ - y₂‖)
    (r : ℝ) :
    ∃ C, ∀ y y', ‖y‖ < r → ‖y'‖ < r →
      sqHellinger (bayesPosterior μ₀ Φ y) (bayesPosterior μ₀ Φ y') ≤ C * ‖y - y'‖ ^ 2 := by
  rcases le_or_gt r 0 with hr | hr
  · exact ⟨0, fun y _ hy _ ↦ absurd hy (not_lt.2 (hr.trans (norm_nonneg y)))⟩
  obtain ⟨α, hα, hfin⟩ := hμ₀
  obtain ⟨M, hM⟩ := hlow (α / 3) (by positivity) r hr
  obtain ⟨K, hK⟩ := hlip (α / 3) (by positivity) r hr
  have hg : Integrable (fun u ↦ Real.exp (α * ‖u‖ ^ 2)) μ₀ :=
    ⟨(((measurable_norm.pow_const 2).const_mul α).exp).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u ↦ (Real.exp_pos _).le)).2 hfin.lt_top⟩
  -- The prior is finite, since `exp(α ‖u‖²) ≥ 1`.
  have : IsFiniteMeasure μ₀ := ⟨(lintegral_one (μ := μ₀) ▸ lintegral_mono fun u ↦
    ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity))).trans_lt hfin.lt_top⟩
  -- On the ball the evidence is finite, so `exp(-Φ(·; y))` is integrable.
  have hint (y : Y) (hy : ‖y‖ < r) : Integrable (fun u ↦ Real.exp (-Φ u y)) μ₀ := by
    obtain ⟨M, hM⟩ := hlow α hα r hr
    have hmeas := (measurable_likelihood (hm y)).aemeasurable (μ := μ₀)
    exact (integrable_exp_neg_iff_evidence_ne_top hmeas).2
      (bayesPosterior_isProbabilityMeasure μ₀ Φ y hmeas hfin
        (ae_of_all _ fun u ↦ hM u y hy)).2.1
  obtain ⟨L, hL, hLle⟩ := exists_pos_le_integral_exp_neg hα hg hm hr hM hint hK
  have hsq (y : Y) (u : X) : Real.exp (-Φ u y / 2) ^ 2 = Real.exp (-Φ u y) := by
    rw [sq, Real.exp_half_mul_exp_half]
  -- `a_y = exp(-Φ(·; y) / 2)` is square integrable on the ball.
  have hmem (y : Y) (hy : ‖y‖ < r) : MemLp (fun u ↦ Real.exp (-Φ u y / 2)) 2 μ₀ :=
    (memLp_two_iff_integrable_sq (f := fun u ↦ Real.exp (-Φ u y / 2))
      ((hm y).neg.div_const 2).exp.aestronglyMeasurable).2 (by simpa only [hsq] using hint y hy)
  have hA (y : Y) (hy : ‖y‖ < r) : L ≤ ∫ u, Real.exp (-Φ u y / 2) ^ 2 ∂μ₀ := by
    simpa only [hsq] using hLle y hy
  refine ⟨Real.exp (-M + 2 * K) / 4 * (∫ u, Real.exp (α * ‖u‖ ^ 2) ∂μ₀) / L,
    fun y y' hy hy' ↦ ?_⟩
  rw [bayesPosterior_eq_withDensity_sq (hm y), bayesPosterior_eq_withDensity_sq (hm y')]
  refine (sqHellinger_withDensity_sq_div_le (hmem y hy).aestronglyMeasurable
    (hmem y' hy').aestronglyMeasurable (hL.trans_le (hA y hy)) (hL.trans_le (hA y' hy'))).trans ?_
  have hD := integral_sq_exp_neg_half_sub_le hM hK hy hy' (hmem y hy) (hmem y' hy') hg
  have hs : L ≤ √((∫ u, Real.exp (-Φ u y / 2) ^ 2 ∂μ₀) * ∫ u, Real.exp (-Φ u y' / 2) ^ 2 ∂μ₀) :=
    Real.le_sqrt_of_sq_le (by nlinarith [hA y hy, hA y' hy'])
  calc _ ≤ Real.exp (-M + 2 * K) / 4 * ‖y - y'‖ ^ 2 * (∫ u, Real.exp (α * ‖u‖ ^ 2) ∂μ₀) / L :=
        div_le_div₀ (by positivity) hD hL hs
    _ = _ := by ring

end TauCeti
