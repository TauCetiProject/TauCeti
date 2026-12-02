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

Both follow from the PAC-Bayesian bound for families of real random variables `X θ` whose moment
generating functions are sub-Gaussian with a common parameter `σ`
(`TauCeti.measure_exists_integral_gt_klDiv_add_log_le_of_hasSubgaussianMGF`): with probability
at least `1 − δ`, every posterior of finite relative entropy has
`∫ X θ dρ(θ) ≤ σ β / 2 + (KL(ρ‖π) + log (1 / δ)) / β`. Catoni's bound takes for `X θ` the
deviation of the empirical risk from the risk, which is sub-Gaussian with parameter `1 / (4n)` by
Hoeffding's lemma (`TauCeti.PACBayes.hasSubgaussianMGF_risk_sub_empiricalRisk`).

## Main results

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

namespace TauCeti.PACBayes

variable {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z] (P : Measure Z)
  [IsProbabilityMeasure P] (π : Measure Θ) [IsProbabilityMeasure π] {ℓ : Θ → Z → ℝ} {n : ℕ}

omit [MeasurableSpace Θ] [MeasurableSpace Z] in
/-- A loss with values in `[0, 1]` is bounded in norm by `1`. -/
private lemma norm_le_one_of_mem_Icc (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1) (θ : Θ) (z : Z) :
    ‖ℓ θ z‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(hb θ z).1], (hb θ z).2⟩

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
  rw [integral_risk_sub_empiricalRisk (P := P) (ρ := ρ) hℓ (norm_le_one_of_mem_Icc hb) S,
    inv_four_mul_mul_div_two]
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
  rw [integral_risk_sub_empiricalRisk (P := P) (ρ := ρ) hℓ (norm_le_one_of_mem_Icc hb) S,
    inv_four_mul_mul_div_two]
  linarith

end TauCeti.PACBayes
