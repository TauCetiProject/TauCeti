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
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# The PAC-Bayesian change of measure inequality

Let the exponent `f θ ω` be jointly measurable in the hypothesis and the sample, with exponential
moment at most one for almost every hypothesis under the prior `π`, which may be any finite measure,
and fix `δ > 0` before the sample is seen. Then, with probability at least `1 − δ`, every posterior
`ρ`, that is, every probability measure of finite relative entropy to `π`, satisfies
`∫ f θ ω dρ(θ) ≤ KL(ρ‖π) + log (1 / δ)`. The exceptional set of samples does not depend on `ρ`, so
the posterior may be chosen after observing the sample. That set need not be measurable: "with
probability at least `1 − δ`" means that its outer measure is at most `δ`.

The argument combines Markov's inequality with the variational lower bound
`TauCeti.ofReal_exp_integral_sub_klDiv_le_lintegral` for the relative entropy. See
P. Alquier, *User-friendly introduction to PAC-Bayes bounds*, Lemma 2.2 and proof of Theorem 2.1,
and O. Catoni, *PAC-Bayesian supervised classification*, Theorem 1.1.4.

The integral of the exponent `f θ ω` over the posterior is a Bochner integral, which is `0` when the
exponent is not integrable, so the inequality says nothing there.
`MeasureTheory.Measure.measure_exists_integral_gt_klDiv_add_log_le_of_ae_le` covers exponents
unbounded above: the bound holds, outside one exceptional set, for the integral of every function
`g` that is integrable and almost everywhere at most `f · ω` for the posterior, and for every
measure on the samples.

Let `X θ` be real random variables, jointly measurable in the hypothesis and the sample, whose
moment generating functions are sub-Gaussian with a common parameter `σ` for almost every hypothesis
under the prior, and fix `β > 0` and `δ > 0` before the sample is seen. The inequality applied to
the exponent `β X θ − σ β² / 2` gives a PAC-Bayesian bound: with probability at least `1 − δ`, every
posterior of finite relative entropy has
`∫ X θ dρ(θ) ≤ σ β / 2 + (KL(ρ‖π) + log (1 / δ)) / β`
(`MeasureTheory.Measure.measure_exists_integral_gt_klDiv_add_log_le_of_hasSubgaussianMGF`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Function Set
open Real (exp log)
open scoped ENNReal NNReal

namespace TauCeti

/-- **The change of measure inequality for integrable lower bounds of the exponent.** Let the
exponent `f θ ω` be jointly measurable in the hypothesis and the sample, with exponential moment at
most one under the measure `μ` on samples for `π`-almost every hypothesis, and let `δ > 0`. Then the
samples on which some posterior `ρ` of finite relative entropy to `π`, and some `ρ`-integrable `g`
with `g θ ≤ f θ ω` for `ρ`-almost every `θ`, have `KL(ρ‖π) + log (1 / δ) < ∫ g dρ` have outer
measure at most `δ`. The exponent `f · ω` need not be `ρ`-integrable. The prior `π` may be any
finite measure, and `μ` any measure. -/
theorem _root_.MeasureTheory.Measure.measure_exists_integral_gt_klDiv_add_log_le_of_ae_le
    {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω] (μ : Measure Ω) (π : Measure Θ)
    [IsFiniteMeasure π] {f : Θ → Ω → ℝ} (hf : Measurable (uncurry f))
    (hmoment : ∀ᵐ θ ∂π, ∫⁻ ω, ENNReal.ofReal (exp (f θ ω)) ∂μ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | ∃ (ρ : Measure Θ) (g : Θ → ℝ), IsProbabilityMeasure ρ ∧ klDiv ρ π ≠ ∞ ∧
      Integrable g ρ ∧ (∀ᵐ θ ∂ρ, g θ ≤ f θ ω) ∧
        (klDiv ρ π).toReal + log (1 / δ) < ∫ θ, g θ ∂ρ} ≤ ENNReal.ofReal δ := by
  rcases eq_zero_or_neZero π with rfl | _
  · -- the relative entropy of a probability measure to `0` is infinite
    refine (measure_mono_null ?_ measure_empty).trans_le zero_le
    rintro ω ⟨ρ, -, hρ, hKL, -⟩
    exact hKL klDiv_zero_right
  have hmeas : Measurable (uncurry fun θ ω ↦ ENNReal.ofReal (exp (f θ ω))) :=
    hf.exp.ennreal_ofReal
  -- `μ` has an integrable exponential weight
  have : SigmaFinite μ := by
    obtain ⟨θ, hθ⟩ := hmoment.exists
    exact Measure.sigmaFinite_of_integrable_exp ((lintegral_ofReal_ne_top_iff_integrable
      hf.of_uncurry_left.exp.aestronglyMeasurable (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).1
        (hθ.trans_lt ENNReal.one_lt_top).ne)
  let F (ω : Ω) := ∫⁻ θ, ENNReal.ofReal (exp (f θ ω)) ∂π
  have hmean : ∫⁻ ω, F ω ∂μ ≤ ENNReal.ofReal (π.real univ) := calc
    _ = ∫⁻ θ, ∫⁻ ω, ENNReal.ofReal (exp (f θ ω)) ∂μ ∂π :=
      (lintegral_lintegral_swap hmeas.aemeasurable).symm
    _ ≤ ∫⁻ _ : Θ, 1 ∂π := lintegral_mono_ae hmoment
    _ = _ := by simp
  -- the threshold `exp (m - 1) / δ` accounts for the mass `m` of `π`
  refine (measure_mono (t := {ω | ENNReal.ofReal (exp (π.real univ - 1) / δ) ≤ F ω}) ?_).trans ?_
  · rintro ω ⟨ρ, g, hρ, hKL, hg, hgf, hbad⟩
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (ofReal_exp_integral_sub_klDiv_le_lintegral hKL hg hgf)
    rw [one_div, Real.log_inv] at hbad
    rw [← Real.exp_log hδ, ← Real.exp_sub, Real.exp_le_exp]
    linarith
  · have hpos : 0 < exp (π.real univ - 1) / δ := by positivity
    refine (meas_ge_le_lintegral_div hmeas.lintegral_prod_left.aemeasurable
      (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top).trans ?_
    refine (ENNReal.div_le_div_right hmean _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos hpos]
    refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hpos).2 ?_)
    rw [mul_div_cancel₀ _ hδ.ne']
    linarith [Real.add_one_le_exp (π.real univ - 1)]

/-- **The change of measure inequality.** Let `μ` be a measure on samples of total mass at most one,
and let the exponent `f θ ω` be jointly measurable in the hypothesis and the sample, with
exponential moment at most one under `μ` for `π`-almost every hypothesis. For `δ > 0`, the samples
on which some posterior `ρ` of finite relative entropy to `π` has
`KL(ρ‖π) + log (1 / δ) < ∫ f θ ω dρ(θ)` have outer measure at most `δ`. The prior `π`, which may be
any finite measure, is fixed and the posterior ranges over all probability measures of finite
relative entropy to `π`. -/
theorem _root_.MeasureTheory.Measure.measure_exists_integral_gt_klDiv_add_log_le {Θ Ω : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Ω] (μ : Measure Ω) (hμ : μ univ ≤ 1) (π : Measure Θ)
    [IsFiniteMeasure π] {f : Θ → Ω → ℝ} (hf : Measurable (uncurry f))
    (hmoment : ∀ᵐ θ ∂π, ∫⁻ ω, ENNReal.ofReal (exp (f θ ω)) ∂μ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | ∃ ρ : Measure Θ, IsProbabilityMeasure ρ ∧ klDiv ρ π ≠ ∞ ∧
      (klDiv ρ π).toReal + log (1 / δ) < ∫ θ, f θ ω ∂ρ} ≤ ENNReal.ofReal δ := by
  rcases le_or_gt 1 δ with hlarge | hsmall
  · exact ((measure_mono (subset_univ _)).trans hμ).trans (by
      simpa using ENNReal.ofReal_le_ofReal hlarge)
  refine (measure_mono ?_).trans
    (μ.measure_exists_integral_gt_klDiv_add_log_le_of_ae_le π hf hmoment hδ)
  rintro ω ⟨ρ, hρ, hKL, hbad⟩
  have hlog := Real.log_nonneg (one_le_one_div hδ hsmall.le)
  -- the integral exceeds a nonnegative bound, so it is not the junk value `0`
  have hint : Integrable (fun θ ↦ f θ ω) ρ :=
    .of_integral_ne_zero (lt_of_le_of_lt (by positivity) hbad).ne'
  exact ⟨ρ, fun θ ↦ f θ ω, hρ, hKL, hint, ae_of_all _ fun _ ↦ le_rfl, hbad⟩

/-- **The PAC-Bayesian bound for sub-Gaussian families.** Let `X θ` be real random variables indexed
by hypotheses, jointly measurable, and let `π` be a finite measure such that for `π`-almost every
hypothesis `X θ` has a sub-Gaussian moment generating function with parameter `σ` under the measure
`μ`. For `β > 0` and `δ > 0`, the outcomes on which some posterior `ρ` of finite relative entropy to
`π` has `σ β / 2 + (KL(ρ‖π) + log (1 / δ)) / β < ∫ X θ dρ(θ)` have outer measure at most
`δ`. Nothing is assumed on the total mass of `μ`: the sub-Gaussian bound at `0` makes it at most
one, unless `π = 0`, when there is no such posterior. -/
theorem
    _root_.MeasureTheory.Measure.measure_exists_integral_gt_klDiv_add_log_le_of_hasSubgaussianMGF
    {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω] (μ : Measure Ω) (π : Measure Θ)
    [IsFiniteMeasure π] {X : Θ → Ω → ℝ}
    (hX : Measurable (uncurry X)) {σ : ℝ≥0} (hσ : ∀ᵐ θ ∂π, HasSubgaussianMGF (X θ) σ μ)
    {β : ℝ} (hβ : 0 < β) {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | ∃ ρ : Measure Θ, IsProbabilityMeasure ρ ∧ klDiv ρ π ≠ ∞ ∧
      σ * β / 2 + ((klDiv ρ π).toReal + log (1 / δ)) / β < ∫ θ, X θ ω ∂ρ} ≤
        ENNReal.ofReal δ := by
  rcases eq_zero_or_neZero π with rfl | _
  · refine (measure_mono_null ?_ measure_empty).trans_le zero_le
    rintro ω ⟨ρ, hρ, hKL, -⟩
    exact hKL klDiv_zero_right
  have hμ : μ univ ≤ 1 := hσ.exists.elim fun _ h ↦ h.measure_univ_le_one
  rcases le_or_gt 1 δ with hlarge | hsmall
  · exact ((measure_mono (subset_univ _)).trans hμ).trans (by
      simpa using ENNReal.ofReal_le_ofReal hlarge)
  set c : ℝ := σ * β ^ 2 / 2 with hc
  refine (measure_mono ?_).trans (μ.measure_exists_integral_gt_klDiv_add_log_le hμ π
    (f := fun θ ω ↦ β * X θ ω - c) ((hX.const_mul β).sub_const c) ?_ hδ)
  · rintro ω ⟨ρ, hρ, hKL, hbad⟩
    refine ⟨ρ, hρ, hKL, ?_⟩
    have hlog := Real.log_nonneg (one_le_one_div hδ hsmall.le)
    -- the integral exceeds a nonnegative bound, so it is not the junk value `0`
    have hint : Integrable (fun θ ↦ X θ ω) ρ :=
      .of_integral_ne_zero (lt_of_le_of_lt (by positivity) hbad).ne'
    -- multiplying the violated bound by `β` gives the violated change of measure bound
    have h := mul_lt_mul_of_pos_left hbad hβ
    rw [mul_add, mul_div_cancel₀ _ hβ.ne'] at h
    rw [integral_sub (hint.const_mul β) (integrable_const c), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  · filter_upwards [hσ] with θ h
    simp_rw [Real.exp_sub, ENNReal.ofReal_div_of_pos (Real.exp_pos c), div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (by simp [Real.exp_pos]),
      ← ofReal_mgf_eq_lintegral (h.integrable_exp_mul β), ← div_eq_mul_inv]
    refine ENNReal.div_le_of_le_mul ?_
    simpa [hc, mul_right_comm] using ENNReal.ofReal_le_ofReal (h.mgf_le β)

end TauCeti
