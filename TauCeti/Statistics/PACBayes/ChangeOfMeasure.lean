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
This allows the posterior to be chosen after observing the sample. The prior may be any finite
measure.

The argument combines Markov's inequality with the variational lower bound
`TauCeti.ofReal_integral_sub_integral_exp_sub_one_le_klDiv` for the relative entropy. See
P. Alquier, *User-friendly introduction to PAC-Bayes bounds*, Lemma 2.2 and proof of Theorem 2.1,
and O. Catoni, *PAC-Bayesian supervised classification*, Theorem 1.1.4.

The integral of the exponent `f θ ω` over the posterior is a Bochner integral, which is `0` when
the exponent is not integrable, so the inequality says nothing there.
`TauCeti.measure_exists_integral_gt_klDiv_add_log_le_of_ae_le` covers exponents unbounded above: the
bound holds, outside one exceptional set, for the integral of every function `g ≤ f · ω` that is
integrable for the posterior, and for every measure on the samples.

For a family of real random variables `X θ` whose moment generating functions are sub-Gaussian with
a common parameter `σ`, the inequality applied to the exponent `β X θ − σ β² / 2` gives a
PAC-Bayesian bound: with probability at least `1 − δ`, every posterior of finite relative entropy
has `∫ X θ dρ(θ) ≤ σ β / 2 + (KL(ρ‖π) + log (1 / δ)) / β`
(`TauCeti.measure_exists_integral_gt_klDiv_add_log_le_of_hasSubgaussianMGF`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Function Set
open Real (exp log)
open scoped ENNReal NNReal

namespace TauCeti

/-- The change of measure step for one sample: the variational lower bound for relative entropy with
respect to a finite measure `π`, solved for the exponential moment of `f`. The integral over `ρ` is
that of an integrable function `g ≤ f`. -/
private lemma ofReal_exp_integral_sub_klDiv_le_lintegral {Θ : Type*} [MeasurableSpace Θ]
    {π ρ : Measure Θ} [IsFiniteMeasure π] [IsProbabilityMeasure ρ] {f g : Θ → ℝ}
    (hf : Measurable f) (hKL : klDiv ρ π ≠ ∞) (hg : Integrable g ρ) (hgf : ∀ᵐ θ ∂ρ, g θ ≤ f θ) :
    ENNReal.ofReal (exp (∫ θ, g θ ∂ρ - (klDiv ρ π).toReal + π.real univ - 1)) ≤
      ∫⁻ θ, ENNReal.ofReal (exp (f θ)) ∂π := by
  set s : ℝ := ∫ θ, g θ ∂ρ - (klDiv ρ π).toReal + π.real univ - 1 with hs
  by_contra! hF
  -- `h` is a version of `g` that is at most `f` everywhere
  let h (θ : Θ) : ℝ := min (hg.1.mk g θ) (f θ)
  have hgh : g =ᵐ[ρ] h := by
    filter_upwards [hg.1.ae_eq_mk, hgf] with θ h₁ h₂
    simp [h, ← h₁, h₂]
  have hlt : ∫⁻ θ, ENNReal.ofReal (exp (h θ)) ∂π < ENNReal.ofReal (exp s) := by
    refine (lintegral_mono fun θ ↦ ?_).trans_lt hF
    gcongr
    exact min_le_right _ _
  have hnonneg := ae_of_all π fun θ ↦ (Real.exp_pos (h θ)).le
  have hexp : Integrable (fun θ ↦ exp (h θ)) π :=
    (lintegral_ofReal_ne_top_iff_integrable
      (hg.1.measurable_mk.min hf).exp.aestronglyMeasurable hnonneg).1 (hlt.trans_le le_top).ne
  have hZ : (∫ θ, exp (h θ) ∂π) * exp (-s) < 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hexp hnonneg,
      ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)] at hlt
    rwa [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  have hh := hg.congr hgh
  have hDV := (ENNReal.ofReal_le_iff_le_toReal hKL).1
    (ofReal_integral_sub_integral_exp_sub_one_le_klDiv (f := fun θ ↦ h θ + -s)
      (hh.add (integrable_const _)) (by simpa only [Real.exp_add] using hexp.mul_const _))
  simp_rw [Real.exp_add] at hDV
  rw [integral_add hh (integrable_const _), ← integral_congr_ae hgh,
    integral_sub (hexp.mul_const _) (integrable_const _), integral_mul_const] at hDV
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hDV
  linarith [hs]

/-- **The change of measure inequality for integrable lower bounds of the exponent.** If `π`-almost
every hypothesis has exponential moment at most one under the measure `μ` on samples, then the
samples on which some posterior `ρ` of finite relative entropy to `π`, and some `ρ`-integrable `g`
with `g θ ≤ f θ ω` for `ρ`-almost every `θ`, have `KL(ρ‖π) + log (1 / δ) < ∫ g dρ` have outer
measure at most `δ`. The exponent `f · ω` need not be `ρ`-integrable. The prior `π` may be any
finite measure, and `μ` any measure. -/
theorem measure_exists_integral_gt_klDiv_add_log_le_of_ae_le {Θ Ω : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Ω] (μ : Measure Ω) (π : Measure Θ) [IsFiniteMeasure π]
    {f : Θ → Ω → ℝ} (hf : Measurable (uncurry f))
    (hmoment : ∀ᵐ θ ∂π, ∫⁻ ω, ENNReal.ofReal (exp (f θ ω)) ∂μ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | ∃ (ρ : Measure Θ) (g : Θ → ℝ), IsProbabilityMeasure ρ ∧ klDiv ρ π ≠ ∞ ∧
      Integrable g ρ ∧ (∀ᵐ θ ∂ρ, g θ ≤ f θ ω) ∧
        (klDiv ρ π).toReal + log (1 / δ) < ∫ θ, g θ ∂ρ} ≤ ENNReal.ofReal δ := by
  rcases eq_zero_or_neZero π with rfl | _
  · -- no probability measure is absolutely continuous with respect to `0`
    refine (measure_mono_null ?_ measure_empty).trans_le zero_le
    rintro ω ⟨ρ, -, hρ, hKL, -⟩
    exact hρ.ne_zero _ (Measure.absolutelyContinuous_zero_iff.1 (klDiv_ne_top_iff.1 hKL).1)
  have hmeas : Measurable (uncurry fun θ ω ↦ ENNReal.ofReal (exp (f θ ω))) :=
    hf.exp.ennreal_ofReal
  -- `μ` has a positive measurable function of finite integral
  have : SFinite μ := by
    obtain ⟨θ, hθ⟩ := hmoment.exists
    have := isFiniteMeasure_withDensity (hθ.trans_lt ENNReal.one_lt_top).ne
    rw [← withDensity_inv_same (μ := μ) (hmeas.of_uncurry_left (x := θ)) (by simp [Real.exp_pos])
      (by simp)]
    infer_instance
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
      (ofReal_exp_integral_sub_klDiv_le_lintegral hf.of_uncurry_right hKL hg hgf)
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

/-- If `π`-almost every hypothesis has exponential moment at most one under the sample law `μ`, the
samples on which some posterior violates the change of measure bound have outer probability
at most `δ`. The prior `π`, which may be any finite measure, is fixed and the posterior ranges over
all probability measures of finite relative entropy to `π`. -/
theorem measure_exists_integral_gt_klDiv_add_log_le {Θ Ω : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Ω] (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ]
    (π : Measure Θ) [IsFiniteMeasure π] {f : Θ → Ω → ℝ}
    (hf : Measurable (Function.uncurry f))
    (hmoment : ∀ᵐ θ ∂π, ∫⁻ ω, ENNReal.ofReal (exp (f θ ω)) ∂μ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | ∃ ρ : Measure Θ, IsProbabilityMeasure ρ ∧ klDiv ρ π ≠ ∞ ∧
      (klDiv ρ π).toReal + log (1 / δ) < ∫ θ, f θ ω ∂ρ} ≤ ENNReal.ofReal δ := by
  rcases le_or_gt 1 δ with hlarge | hsmall
  · exact prob_le_one.trans (by simpa using ENNReal.ofReal_le_ofReal hlarge)
  refine (measure_mono ?_).trans
    (measure_exists_integral_gt_klDiv_add_log_le_of_ae_le μ π hf hmoment hδ)
  rintro ω ⟨ρ, hρ, hKL, hbad⟩
  refine ⟨ρ, fun θ ↦ f θ ω, hρ, hKL, ?_, ae_of_all _ fun _ ↦ le_rfl, hbad⟩
  -- a non-integrable exponent has integral `0`, which no nonnegative bound is below
  by_contra hint
  rw [integral_undef hint] at hbad
  have hlog := Real.log_nonneg (one_le_one_div hδ hsmall.le)
  exact (add_nonneg ENNReal.toReal_nonneg hlog).not_gt hbad

/-- **The PAC-Bayesian bound for sub-Gaussian families.** Let `X θ` be real random variables indexed
by hypotheses, jointly measurable, and let `π` be a finite measure such that for `π`-almost every
hypothesis `X θ` has a sub-Gaussian moment generating function with parameter `σ` under `μ`. For `β
> 0` and `δ > 0`, the outcomes on which some posterior `ρ` of finite relative entropy to `π` has `σ
β / 2 + (KL(ρ‖π) + log (1 / δ)) / β < ∫ X θ dρ(θ)` have outer probability at most `δ`. -/
theorem measure_exists_integral_gt_klDiv_add_log_le_of_hasSubgaussianMGF {Θ Ω : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Ω] (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ]
    (π : Measure Θ) [IsFiniteMeasure π] {X : Θ → Ω → ℝ}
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
