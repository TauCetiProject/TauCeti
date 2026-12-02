/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Statistics.PACBayes.ChangeOfMeasure
public import TauCeti.Statistics.PACBayes.Hoeffding

/-!
# Catoni's PAC-Bayesian bound at a fixed inverse temperature

For a loss with values in `[0, 1]`, a prior `π` on the hypotheses, an i.i.d. sample of size
`n ≥ 1`, an inverse temperature `β > 0` and `δ > 0`, with probability at least `1 − δ` every
posterior `ρ` of finite relative entropy to `π` satisfies
`R(ρ) ≤ r(ρ) + β / (8n) + (KL(ρ‖π) + log (1 / δ)) / β`,
where `R(ρ)` and `r(ρ)` are the risk and the empirical risk averaged over `ρ`. The same bound holds
with the two risks exchanged.

Both follow from a PAC-Bayesian bound for any family of real random variables `X θ` indexed by
hypotheses whose moment generating functions are sub-Gaussian with a common parameter `σ`: with
probability at least `1 − δ`, every posterior of finite relative entropy has
`∫ X θ dρ(θ) ≤ σ β / 2 + (KL(ρ‖π) + log (1 / δ)) / β`. It is the change of measure inequality
`TauCeti.measure_exists_integral_gt_klDiv_add_log_le` applied to the exponent
`β X θ − σ β² / 2`. Catoni's bound takes for `X θ` the deviation of the empirical risk from the
risk, which is sub-Gaussian with parameter `1 / (4n)` by Hoeffding's lemma
(`TauCeti.PACBayes.hasSubgaussianMGF_risk_sub_empiricalRisk`).

## Main results

* `TauCeti.measure_exists_integral_gt_klDiv_add_log_le_of_hasSubgaussianMGF`: the PAC-Bayesian
  bound for sub-Gaussian families.
* `TauCeti.PACBayes.catoni_bound`: Catoni's bound on the risk of every posterior.
* `TauCeti.PACBayes.catoni_bound_empiricalRisk`: Catoni's bound on the empirical risk of every
  posterior.

## References

* P. Alquier, *User-friendly introduction to PAC-Bayes bounds*, Foundations and Trends in
  Machine Learning 17 (2024), arXiv:2110.11216, Theorem 2.1, and (4.2) with its proof.
* O. Catoni, *PAC-Bayesian supervised classification: the thermodynamics of statistical
  learning*, IMS Lecture Notes Monograph Series 56 (2007), arXiv:0712.0248, Theorem 1.1.4.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Function
open Real (exp log)
open scoped ENNReal NNReal

namespace TauCeti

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

namespace TauCeti.PACBayes

variable {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z] (P : Measure Z)
  [IsProbabilityMeasure P] (π : Measure Θ) [IsProbabilityMeasure π] {ℓ : Θ → Z → ℝ} {n : ℕ}

/-- Under a posterior, a loss with values in `[0, 1]` has integrable risk and empirical risk, so the
average of their difference is the difference of their averages. -/
private lemma integral_risk_sub_empiricalRisk (hℓ : Measurable (uncurry ℓ))
    (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1) (ρ : Measure Θ) [IsProbabilityMeasure ρ] (S : Fin n → Z) :
    ∫ θ, risk P ℓ θ - empiricalRisk ℓ S θ ∂ρ =
      ∫ θ, risk P ℓ θ ∂ρ - ∫ θ, empiricalRisk ℓ S θ ∂ρ := by
  have hnorm (θ : Θ) (z : Z) : ‖ℓ θ z‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hb θ z).1], (hb θ z).2⟩
  refine integral_sub (integrable_risk hℓ fun θ ↦ ae_of_all _ (hnorm θ))
    (integrable_empiricalRisk fun i ↦ .of_bound hℓ.of_uncurry_right.aestronglyMeasurable 1
      (ae_of_all _ fun θ ↦ hnorm θ (S i)))

/-- The sub-Gaussian parameter `1 / (4n)` of Hoeffding's lemma at inverse temperature `β` gives the
slack `β / (8n)` of Catoni's bound. -/
private lemma inv_four_mul_mul_div_two (β : ℝ) :
    ((4 * n : ℝ≥0)⁻¹ : ℝ≥0) * β / 2 = β / (8 * n) := by
  push_cast
  ring

/-- **Catoni's bound.** For a jointly measurable loss with values in `[0, 1]`, a prior `π`, a
sample of size `n ≠ 0` drawn from the product of `P`, an inverse temperature `β > 0` and `δ > 0`,
the samples on which some posterior `ρ` of finite relative entropy to `π` has
`r(ρ) + β / (8n) + (KL(ρ‖π) + log (1 / δ)) / β < R(ρ)` have outer probability at most `δ`, where
`R(ρ)` and `r(ρ)` are the risk and the empirical risk averaged over `ρ`. -/
theorem catoni_bound (hn : n ≠ 0) (hℓ : Measurable (uncurry ℓ)) (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1)
    {β : ℝ} (hβ : 0 < β) {δ : ℝ} (hδ : 0 < δ) :
    Measure.pi (fun _ : Fin n ↦ P) {S | ∃ ρ : Measure Θ, IsProbabilityMeasure ρ ∧
      klDiv ρ π ≠ ∞ ∧ ∫ θ, empiricalRisk ℓ S θ ∂ρ + β / (8 * n) +
        ((klDiv ρ π).toReal + log (1 / δ)) / β < ∫ θ, risk P ℓ θ ∂ρ} ≤ ENNReal.ofReal δ := by
  refine (measure_mono ?_).trans
    (measure_exists_integral_gt_klDiv_add_log_le_of_hasSubgaussianMGF _ π
      (X := fun θ S ↦ risk P ℓ θ - empiricalRisk ℓ S θ)
      (((measurable_risk hℓ).comp measurable_fst).sub (measurable_empiricalRisk hℓ))
      (ae_of_all _ fun θ ↦ hasSubgaussianMGF_risk_sub_empiricalRisk hn
        hℓ.of_uncurry_left.aemeasurable (ae_of_all _ (hb θ))) hβ hδ)
  rintro S ⟨ρ, hρ, hKL, hbad⟩
  refine ⟨ρ, hρ, hKL, ?_⟩
  rw [integral_risk_sub_empiricalRisk P hℓ hb ρ S, inv_four_mul_mul_div_two]
  linarith

/-- **Catoni's bound for the empirical risk.** For a jointly measurable loss with values in
`[0, 1]`, a prior `π`, a sample of size `n ≠ 0` drawn from the product of `P`, an inverse
temperature `β > 0` and `δ > 0`, the samples on which some posterior `ρ` of finite relative entropy
to `π` has `R(ρ) + β / (8n) + (KL(ρ‖π) + log (1 / δ)) / β < r(ρ)` have outer probability at most
`δ`, where `R(ρ)` and `r(ρ)` are the risk and the empirical risk averaged over `ρ`. -/
theorem catoni_bound_empiricalRisk (hn : n ≠ 0) (hℓ : Measurable (uncurry ℓ))
    (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1) {β : ℝ} (hβ : 0 < β) {δ : ℝ} (hδ : 0 < δ) :
    Measure.pi (fun _ : Fin n ↦ P) {S | ∃ ρ : Measure Θ, IsProbabilityMeasure ρ ∧
      klDiv ρ π ≠ ∞ ∧ ∫ θ, risk P ℓ θ ∂ρ + β / (8 * n) +
        ((klDiv ρ π).toReal + log (1 / δ)) / β < ∫ θ, empiricalRisk ℓ S θ ∂ρ} ≤
      ENNReal.ofReal δ := by
  refine (measure_mono ?_).trans
    (measure_exists_integral_gt_klDiv_add_log_le_of_hasSubgaussianMGF _ π
      (X := fun θ S ↦ empiricalRisk ℓ S θ - risk P ℓ θ)
      ((measurable_empiricalRisk hℓ).sub ((measurable_risk hℓ).comp measurable_fst))
      (ae_of_all _ fun θ ↦ hasSubgaussianMGF_empiricalRisk_sub_risk hn
        hℓ.of_uncurry_left.aemeasurable (ae_of_all _ (hb θ))) hβ hδ)
  rintro S ⟨ρ, hρ, hKL, hbad⟩
  refine ⟨ρ, hρ, hKL, ?_⟩
  simp_rw [← neg_sub (risk P ℓ _), integral_neg]
  rw [integral_risk_sub_empiricalRisk P hℓ hb ρ S, inv_four_mul_mul_div_two]
  linarith

end TauCeti.PACBayes
