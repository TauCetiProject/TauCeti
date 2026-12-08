/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# The PAC-Bayesian change of measure inequality

An exponential moment bound for each fixed hypothesis gives one exceptional set of samples
outside which an integral bound holds simultaneously for every posterior of finite relative
entropy. The exceptional set is controlled by the exponential moment averaged over the prior.
This allows the posterior to be chosen after observing the sample.

The argument combines Markov's inequality with the Donsker–Varadhan inequality
`TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv`. See P. Alquier,
*User-friendly introduction to PAC-Bayes bounds*, Lemma 2.2 and proof of Theorem 2.1,
and O. Catoni, *PAC-Bayesian supervised classification*, Theorem 1.1.4.

For a family of real random variables `X θ` whose moment generating functions are sub-Gaussian with
a common parameter `σ`, the inequality applied to the exponent `β X θ − σ β² / 2` gives a
PAC-Bayesian bound: with probability at least `1 − δ`, every posterior of finite relative entropy
has `∫ X θ dρ(θ) ≤ σ β / 2 + (KL(ρ‖π) + log (1 / δ)) / β`
(`TauCeti.measure_exists_integral_gt_klDiv_add_log_le_of_hasSubgaussianMGF`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Function
open Real (exp log)
open scoped ENNReal NNReal

namespace TauCeti

/-- If `π`-almost every hypothesis has exponential moment at most one under the sample law `μ`, the
samples on which some posterior violates the change of measure bound have outer probability
at most `δ`. The prior `π` is fixed and the posterior ranges over all probability measures
of finite relative entropy to `π`. -/
theorem measure_exists_integral_gt_klDiv_add_log_le {Θ Ω : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Ω] (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ]
    (π : Measure Θ) [IsProbabilityMeasure π] {f : Θ → Ω → ℝ}
    (hf : Measurable (Function.uncurry f))
    (hmoment : ∀ᵐ θ ∂π, ∫⁻ ω, ENNReal.ofReal (exp (f θ ω)) ∂μ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | ∃ ρ : Measure Θ, IsProbabilityMeasure ρ ∧ klDiv ρ π ≠ ∞ ∧
      (klDiv ρ π).toReal + log (1 / δ) < ∫ θ, f θ ω ∂ρ} ≤ ENNReal.ofReal δ := by
  rcases le_or_gt 1 δ with hlarge | hsmall
  · exact prob_le_one.trans (by simpa using ENNReal.ofReal_le_ofReal hlarge)
  let F (ω : Ω) := ∫⁻ θ, ENNReal.ofReal (exp (f θ ω)) ∂π
  have hmeas : Measurable (Function.uncurry fun θ ω ↦ ENNReal.ofReal (exp (f θ ω))) :=
    hf.exp.ennreal_ofReal
  have hmean : ∫⁻ ω, F ω ∂μ ≤ 1 := calc
    _ = ∫⁻ θ, ∫⁻ ω, ENNReal.ofReal (exp (f θ ω)) ∂μ ∂π :=
      (lintegral_lintegral_swap hmeas.aemeasurable).symm
    _ ≤ ∫⁻ _ : Θ, 1 ∂π := lintegral_mono_ae hmoment
    _ = 1 := by simp
  have hpos : 0 < 1 / δ := one_div_pos.mpr hδ
  refine (measure_mono (t := {ω | ENNReal.ofReal (1 / δ) ≤ F ω}) ?_).trans ?_
  · rintro ω ⟨ρ, hρ, hKL, hbad⟩
    simp only [Set.mem_ofPred_eq]
    by_contra! hsmallF
    have hnonneg := ae_of_all π fun θ ↦ (Real.exp_pos (f θ ω)).le
    have hexp : Integrable (fun θ ↦ exp (f θ ω)) π :=
      (lintegral_ofReal_ne_top_iff_integrable hf.of_uncurry_right.exp.aestronglyMeasurable
        hnonneg).mp (hsmallF.trans ENNReal.ofReal_lt_top).ne
    have hZ : (∫ θ, exp (f θ ω) ∂π) < 1 / δ := by
      apply (ENNReal.ofReal_lt_ofReal_iff hpos).mp
      rwa [ofReal_integral_eq_lintegral_ofReal hexp hnonneg]
    by_cases hint : Integrable (fun θ ↦ f θ ω) ρ
    · have hDV := (ENNReal.ofReal_le_iff_le_toReal hKL).mp
        (ofReal_integral_sub_log_integral_exp_le_klDiv hint hexp)
      linarith [Real.log_le_log (integral_exp_pos hexp) hZ.le]
    · rw [integral_undef hint] at hbad
      have hlog := Real.log_nonneg (one_le_one_div hδ hsmall.le)
      exact (add_nonneg ENNReal.toReal_nonneg hlog).not_gt hbad
  · calc
      _ ≤ (∫⁻ ω, F ω ∂μ) / ENNReal.ofReal (1 / δ) :=
        meas_ge_le_lintegral_div hmeas.lintegral_prod_left.aemeasurable
          (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top
      _ ≤ 1 / ENNReal.ofReal (1 / δ) := by gcongr
      _ = _ := by simp [one_div, ENNReal.ofReal_inv_of_pos hδ]

/-- **The PAC-Bayesian bound for sub-Gaussian families.** Let `X θ` be real random variables
indexed by hypotheses, jointly measurable, such that for `π`-almost every hypothesis `X θ` has a
sub-Gaussian moment generating function with parameter `σ` under `μ`. For `β > 0` and `δ > 0`, the
outcomes on which some posterior `ρ` of finite relative entropy to `π` has
`σ β / 2 + (KL(ρ‖π) + log (1 / δ)) / β < ∫ X θ dρ(θ)` have outer probability at most `δ`. -/
theorem measure_exists_integral_gt_klDiv_add_log_le_of_hasSubgaussianMGF {Θ Ω : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Ω] (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ]
    (π : Measure Θ) [IsProbabilityMeasure π] {X : Θ → Ω → ℝ}
    (hX : Measurable (uncurry X)) {σ : ℝ≥0} (hσ : ∀ᵐ θ ∂π, HasSubgaussianMGF (X θ) σ μ)
    {β : ℝ} (hβ : 0 < β) {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | ∃ ρ : Measure Θ, IsProbabilityMeasure ρ ∧ klDiv ρ π ≠ ∞ ∧
      σ * β / 2 + ((klDiv ρ π).toReal + log (1 / δ)) / β < ∫ θ, X θ ω ∂ρ} ≤
        ENNReal.ofReal δ := by
  rcases le_or_gt 1 δ with hlarge | hsmall
  · exact prob_le_one.trans (by simpa using ENNReal.ofReal_le_ofReal hlarge)
  set c : ℝ := σ * β ^ 2 / 2 with hc
  refine (measure_mono ?_).trans (measure_exists_integral_gt_klDiv_add_log_le μ π
    (f := fun θ ω ↦ β * X θ ω - c) ((hX.const_mul β).sub_const c) ?_ hδ)
  · rintro ω ⟨ρ, hρ, hKL, hbad⟩
    refine ⟨ρ, hρ, hKL, ?_⟩
    by_cases hint : Integrable (fun θ ↦ X θ ω) ρ
    · -- multiplying the violated bound by `β` gives the violated change of measure bound
      have h := mul_lt_mul_of_pos_left hbad hβ
      rw [mul_add, mul_div_cancel₀ _ hβ.ne'] at h
      rw [integral_sub (hint.const_mul β) (integrable_const c), integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
      linarith
    · -- a non-integrable `X (·) ω` has integral `0`, which no nonnegative bound is below
      rw [integral_undef hint] at hbad
      have hlog := Real.log_nonneg (one_le_one_div hδ hsmall.le)
      exact absurd hbad (not_lt.2 (by positivity))
  · filter_upwards [hσ] with θ h
    have hint := (h.integrable_exp_mul β).div_const (exp c)
    rw [← ofReal_integral_eq_lintegral_ofReal (by simpa [Real.exp_sub] using hint)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∫ ω, exp (β * X θ ω - c) ∂μ = mgf (X θ) μ β / exp c := by
          simp [Real.exp_sub, integral_div, mgf]
      _ ≤ exp c / exp c := by
          gcongr
          simpa [hc, mul_comm] using h.mgf_le β
      _ = 1 := div_self (Real.exp_pos c).ne'

end TauCeti
