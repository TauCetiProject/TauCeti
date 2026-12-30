/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Statistics.PACBayes.BernoulliMoment
public import TauCeti.Statistics.PACBayes.ChangeOfMeasure
public import TauCeti.Statistics.PACBayes.Hoeffding
import Mathlib.Analysis.Convex.Integral

/-!
# Catoni's PAC-Bayesian bounds at a fixed inverse temperature

For a jointly measurable loss with values in `[0, 1]`, a prior `π` on the hypotheses, an i.i.d.
sample of size `n ≥ 1`, an inverse temperature `β > 0` and `δ > 0`, with probability at least
`1 − δ` every posterior `ρ` of finite relative entropy to `π` satisfies
`R(ρ) ≤ r(ρ) + β / (8n) + (KL(ρ‖π) + log (1 / δ)) / β`,
where `R(ρ)` and `r(ρ)` are the risk and the empirical risk averaged over `ρ`. The same bound holds
with the two risks exchanged. "With probability at least `1 − δ`" means that the exceptional set of
samples, which need not be measurable, has outer probability at most `δ`.

Both follow from the PAC-Bayesian bound for families of real random variables `X θ`, jointly
measurable in the hypothesis and the sample, whose moment generating functions are sub-Gaussian with
a common parameter `σ`
(`MeasureTheory.Measure.measure_exists_integral_gt_klDiv_add_log_le_of_hasSubgaussianMGF`): for
`β > 0` and `δ > 0` fixed before the sample is seen, with probability at least `1 − δ`, every
posterior of finite relative entropy to the prior has
`∫ X θ dρ(θ) ≤ σ β / 2 + (KL(ρ‖π) + log (1 / δ)) / β`. Catoni's bound takes for `X θ` the
deviation of the empirical risk from the risk, which is sub-Gaussian with parameter `1 / (4n)` by
Hoeffding's lemma (`TauCeti.PACBayes.hasSubgaussianMGF_risk_sub_empiricalRisk`).

Catoni's sharper bound compares the loss with a Bernoulli variable instead of using Hoeffding's
lemma. With `a = β / n` and Catoni's function `Φₐ(p) = −log (1 − p (1 − exp (−a))) / a`
(`TauCeti.PACBayes.catoniPhi`), with probability at least `1 − δ` every posterior of finite
relative entropy satisfies
`R(ρ) ≤ (1 − exp (−a r(ρ) − (KL(ρ‖π) + log (1 / δ)) / n)) / (1 − exp (−a))`.
It follows from the change of measure inequality applied to `β (Φₐ(risk) − empirical risk)`, whose
exponential moment is at most `1`
(`TauCeti.PACBayes.integral_exp_mul_catoniPhi_risk_sub_empiricalRisk_le`), from Jensen's inequality
for the convex function `Φₐ`, and from the inverse of `Φₐ`. For losses with values in `{0, 1}` that
exponential moment is exactly `1`.

## Main results

* `TauCeti.PACBayes.catoni_bound`: Catoni's bound on the risk of every posterior.
* `TauCeti.PACBayes.catoni_bound_empiricalRisk`: Catoni's bound on the empirical risk of every
  posterior.
* `TauCeti.PACBayes.catoni_bernoulli_bound`: Catoni's bound for Bernoulli exponential moments.

## References

* P. Alquier, *User-friendly introduction to PAC-Bayes bounds*, Foundations and Trends in
  Machine Learning 17 (2024), arXiv:2110.11216, Theorem 2.1, (4.2) with its proof, and
  Theorem 3.2.
* O. Catoni, *PAC-Bayesian supervised classification: the thermodynamics of statistical
  learning*, IMS Lecture Notes Monograph Series 56 (2007), arXiv:0712.0248, Theorem 1.1.4 and
  Theorem 1.2.6.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Function
open Real (exp log)
open scoped ENNReal NNReal

namespace TauCeti.PACBayes

variable {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z] (P : Measure Z)
  [IsProbabilityMeasure P] (π : Measure Θ) [IsProbabilityMeasure π] {ℓ : Θ → Z → ℝ} {n : ℕ}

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
    (Measure.measure_exists_integral_gt_klDiv_add_log_le_of_hasSubgaussianMGF _ π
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
    (Measure.measure_exists_integral_gt_klDiv_add_log_le_of_hasSubgaussianMGF _ π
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

/-- Catoni's exponential moment bound for a loss with values in `[0, 1]`, as a lower integral,
the form the change of measure inequality takes. -/
private lemma lintegral_exp_mul_catoniPhi_risk_sub_empiricalRisk_le (hℓ : Measurable (uncurry ℓ))
    (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1) (θ : Θ) (β : ℝ) :
    ∫⁻ S, ENNReal.ofReal (exp (β * (catoniPhi (β / n) (risk P ℓ θ) - empiricalRisk ℓ S θ)))
      ∂(Measure.pi fun _ : Fin n ↦ P) ≤ 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ← ENNReal.ofReal_one]
  · exact ENNReal.ofReal_le_ofReal (integral_exp_mul_catoniPhi_risk_sub_empiricalRisk_le
      (ae_of_all _ (hb θ)) β)
  · refine ProbabilityTheory.integrable_exp_mul_of_mem_Icc
      (a := catoniPhi (β / n) (risk P ℓ θ) - 1) (b := catoniPhi (β / n) (risk P ℓ θ))
      ((measurable_empiricalRisk hℓ).of_uncurry_left.aemeasurable.const_sub _)
      (ae_of_all _ fun S ↦ ⟨?_, ?_⟩)
    · linarith [empiricalRisk_le_one (fun z ↦ (hb θ z).2) S]
    · linarith [empiricalRisk_nonneg (fun z ↦ (hb θ z).1) S]

/-- **Catoni's bound for Bernoulli exponential moments.** For a jointly measurable loss with
values in `[0, 1]`, a prior `π`, a sample of size `n ≠ 0` drawn from the product of `P`, an inverse
temperature `β > 0` and `δ > 0`, the samples on which some posterior `ρ` of finite relative entropy
to `π` has
`(1 − exp (−(β / n) r(ρ) − (KL(ρ‖π) + log (1 / δ)) / n)) / (1 − exp (−β / n)) < R(ρ)` have outer
probability at most `δ`, where `R(ρ)` and `r(ρ)` are the risk and the empirical risk averaged over
`ρ`. -/
theorem catoni_bernoulli_bound (hn : n ≠ 0) (hℓ : Measurable (uncurry ℓ))
    (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1) {β : ℝ} (hβ : 0 < β) {δ : ℝ} (hδ : 0 < δ) :
    Measure.pi (fun _ : Fin n ↦ P) {S | ∃ ρ : Measure Θ, IsProbabilityMeasure ρ ∧
      klDiv ρ π ≠ ∞ ∧ (1 - exp (-(β / n) * ∫ θ, empiricalRisk ℓ S θ ∂ρ -
        ((klDiv ρ π).toReal + log (1 / δ)) / n)) / (1 - exp (-(β / n))) <
          ∫ θ, risk P ℓ θ ∂ρ} ≤ ENNReal.ofReal δ := by
  set a := β / n with ha_def
  have ha : 0 < a := div_pos hβ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
  have hrisk (θ : Θ) : risk P ℓ θ ∈ Icc 0 1 := risk_mem_Icc (ae_of_all _ (hb θ))
  have hΦ : Measurable fun θ ↦ catoniPhi a (risk P ℓ θ) :=
    (measurable_catoniPhi a).comp (measurable_risk hℓ)
  refine (measure_mono ?_).trans
    (Measure.measure_exists_integral_gt_klDiv_add_log_le _ prob_le_one π
    (f := fun θ S ↦ β * (catoniPhi a (risk P ℓ θ) - empiricalRisk ℓ S θ))
    (((hΦ.comp measurable_fst).sub (measurable_empiricalRisk hℓ)).const_mul β)
    (ae_of_all _ fun θ ↦ lintegral_exp_mul_catoniPhi_risk_sub_empiricalRisk_le P hℓ hb θ β) hδ)
  rintro S ⟨ρ, hρ, hKL, hbad⟩
  refine ⟨ρ, hρ, hKL, ?_⟩
  by_contra! hgood
  have hRint : Integrable (risk P ℓ) ρ := integrable_risk hℓ fun θ ↦
    ae_of_all _ fun z ↦ norm_le_one_of_mem_Icc hb θ z
  have hΦint : Integrable (fun θ ↦ catoniPhi a (risk P ℓ θ)) ρ :=
    .of_mem_Icc 0 1 hΦ.aemeasurable (ae_of_all _ fun θ ↦ mapsTo_catoniPhi ha (hrisk θ))
  have hrint : Integrable (empiricalRisk ℓ S) ρ := integrable_empiricalRisk fun i ↦
    .of_bound hℓ.of_uncurry_right.aestronglyMeasurable 1
      (ae_of_all _ fun θ ↦ norm_le_one_of_mem_Icc hb θ (S i))
  have hR1 : ∫ θ, risk P ℓ θ ∂ρ ≤ 1 :=
    (integral_mono hRint (integrable_const 1) fun θ ↦ (hrisk θ).2).trans_eq (by simp)
  -- Jensen's inequality for the convex function `Φₐ`
  have hJ := (convexOn_catoniPhi ha).map_integral_le (continuousOn_catoniPhi ha) isClosed_Iic
    (ae_of_all _ fun θ ↦ (hrisk θ).2) hRint hΦint
  rw [integral_const_mul, integral_sub hΦint hrint] at hgood
  refine hbad.not_ge ((catoniPhi_le_iff ha hR1 (q := ∫ θ, empiricalRisk ℓ S θ ∂ρ +
    ((klDiv ρ π).toReal + log (1 / δ)) / β)).1 ?_ |>.trans_eq ?_)
  · rw [← sub_le_iff_le_add', le_div_iff₀ hβ, mul_comm]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hJ _) hβ.le).trans hgood
  · have hexp : -(a * (∫ θ, empiricalRisk ℓ S θ ∂ρ + ((klDiv ρ π).toReal + log (1 / δ)) / β)) =
        -(β / n) * ∫ θ, empiricalRisk ℓ S θ ∂ρ - ((klDiv ρ π).toReal + log (1 / δ)) / n := by
      rw [ha_def]
      field_simp
      ring
    rw [hexp]

end TauCeti.PACBayes
