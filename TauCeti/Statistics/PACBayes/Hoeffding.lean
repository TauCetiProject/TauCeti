/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Statistics.PACBayes.Risk
import TauCeti.Probability.Concentration.SubgaussianTail

/-!
# Hoeffding's exponential moment bound for the empirical risk

For a loss with values in `[0, 1]` at a hypothesis `θ` and an i.i.d. sample of size `n ≥ 1`, the
deviation of the empirical risk from the risk has a sub-Gaussian moment generating function with
parameter `1 / (4n)`, so for every real `β`
`E exp (β (risk − empirical risk)) ≤ exp (β² / (8n))`, and likewise with the two risks exchanged.
These are the exponential moment bounds for a single hypothesis that, combined with the
PAC-Bayesian change of measure inequality `TauCeti.measure_exists_integral_gt_klDiv_add_log_le`,
give Catoni's bound at a fixed inverse temperature.
By Fubini's theorem the first bound also holds for the average of the exponential moment over a
probability measure on hypotheses fixed before the sample; this averaged bound feeds the oracle
inequality in expectation for the Gibbs posterior,
`TauCeti.PACBayes.integral_risk_gibbsPosterior_le`.
The same sub-Gaussian bound gives the two-sided tail `2 exp (-2 n ε²)` of the deviation,
`TauCeti.PACBayes.measureReal_abs_empiricalRisk_sub_risk_ge_le`.

The proof combines Hoeffding's lemma `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc` for each
coordinate of the sample, the independence of the coordinates under the product law
(`ProbabilityTheory.iIndepFun_pi`), and the additivity of sub-Gaussian parameters over
independent sums (`ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun`).

## References

* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer.
  Statist. Assoc. 58 (1963).
* P. Alquier, *User-friendly introduction to PAC-Bayes bounds*, Foundations and Trends in
  Machine Learning 17 (2024), arXiv:2110.11216, Lemma 1.1 and the proof of Theorem 2.1.
-/

public section

open MeasureTheory ProbabilityTheory Set
open Real (exp)
open scoped NNReal

namespace TauCeti.PACBayes

variable {Θ Z : Type*} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P]
  {ℓ : Θ → Z → ℝ} {θ : Θ} {n : ℕ}

/-- **Hoeffding's inequality for the empirical risk**, in sub-Gaussian form. For a loss with
values in `[0, 1]` at `θ` and a sample of size `n ≠ 0` drawn from the product of `P`, the
deviation of the empirical risk from the risk at `θ` has a sub-Gaussian moment generating function
with parameter `1 / (4n)`. -/
theorem hasSubgaussianMGF_empiricalRisk_sub_risk (hn : n ≠ 0) (hm : AEMeasurable (ℓ θ) P)
    (hb : ∀ᵐ z ∂P, ℓ θ z ∈ Icc 0 1) :
    HasSubgaussianMGF (fun S ↦ empiricalRisk ℓ S θ - risk P ℓ θ) (4 * n : ℝ≥0)⁻¹
      (Measure.pi fun _ : Fin n ↦ P) := by
  -- each coordinate of the sample, scaled by `1 / n` and centred, takes values in an interval
  -- of length `1 / n`, so it is sub-Gaussian with parameter `1 / (4n²)` (Hoeffding's lemma)
  have hb' : ∀ᵐ z ∂P, ℓ θ z / n ∈ Icc 0 (n : ℝ)⁻¹ := by
    filter_upwards [hb] with z hz
    exact ⟨div_nonneg hz.1 n.cast_nonneg,
      by simpa using div_le_div_of_nonneg_right hz.2 n.cast_nonneg⟩
  have hcoord (i : Fin n) : HasSubgaussianMGF (fun S : Fin n → Z ↦ ℓ θ (S i) / n - risk P ℓ θ / n)
      ((‖(n : ℝ)⁻¹ - 0‖₊ / 2) ^ 2) (Measure.pi fun _ : Fin n ↦ P) := by
    have hqmp := (measurePreserving_eval (fun _ : Fin n ↦ P) i).quasiMeasurePreserving
    have h := hasSubgaussianMGF_of_mem_Icc
      ((hm.div_const _).comp_quasiMeasurePreserving hqmp) (hqmp.ae hb')
    simpa [Function.comp_def, integral_div,
      integral_comp_eval (μ := fun _ : Fin n ↦ P) hm.aestronglyMeasurable, risk_def] using h
  -- the coordinates are independent, so the parameters add up to `1 / (4n)`
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun
    (iIndepFun_pi (X := fun _ z ↦ ℓ θ z / n - risk P ℓ θ / n) fun _ ↦
      (hm.div_const _).sub_const _) (s := Finset.univ) fun i _ ↦ hcoord i
  convert hsum.congr (ae_of_all _ fun S ↦ ?_) using 1
  · apply NNReal.eq
    simp only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat,
      NNReal.coe_pow, NNReal.coe_div, sub_zero, nnNorm_inv, Real.nnNorm_natCast,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  · simp only [empiricalRisk_def, Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_right_inj]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn)

/-- **Hoeffding's inequality for the empirical risk**, in sub-Gaussian form, for the deviation of
the risk from the empirical risk. -/
theorem hasSubgaussianMGF_risk_sub_empiricalRisk (hn : n ≠ 0) (hm : AEMeasurable (ℓ θ) P)
    (hb : ∀ᵐ z ∂P, ℓ θ z ∈ Icc 0 1) :
    HasSubgaussianMGF (fun S ↦ risk P ℓ θ - empiricalRisk ℓ S θ) (4 * n : ℝ≥0)⁻¹
      (Measure.pi fun _ : Fin n ↦ P) :=
  (hasSubgaussianMGF_empiricalRisk_sub_risk hn hm hb).neg.congr
    (ae_of_all _ fun _ ↦ by simp)

/-- **Hoeffding's inequality for the empirical risk**, two-sided tail. For a loss with values in
`[0, 1]` at `θ` and a sample of size `n` drawn from the product of `P`, the empirical risk deviates
from the risk by at least `ε ≥ 0` with probability at most `2 exp (-2 n ε²)`. For `n = 0` the bound
is `2`. -/
theorem measureReal_abs_empiricalRisk_sub_risk_ge_le (hm : AEMeasurable (ℓ θ) P)
    (hb : ∀ᵐ z ∂P, ℓ θ z ∈ Icc 0 1) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ P).real {S | ε ≤ |empiricalRisk ℓ S θ - risk P ℓ θ|} ≤
      2 * exp (-(2 * n * ε ^ 2)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact measureReal_le_one.trans (by norm_num)
  · have h := hasSubgaussianMGF_empiricalRisk_sub_risk hn hm hb
    refine (h.measureReal_abs_ge_le hε).trans_eq ?_
    congr 2
    push_cast
    field_simp
    ring

/-- A real random variable with a sub-Gaussian moment generating function of parameter `1 / (4n)`
has exponential moments `E exp (β X) ≤ exp (β² / (8n))`. -/
private lemma integral_exp_mul_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (h : HasSubgaussianMGF X (4 * n : ℝ≥0)⁻¹ μ) (β : ℝ) :
    ∫ ω, exp (β * X ω) ∂μ ≤ exp (β ^ 2 / (8 * n)) :=
  calc _ = mgf X μ β := by rw [mgf]
    _ ≤ _ := h.mgf_le β
    _ = _ := by
      congr 1
      push_cast
      field_simp
      ring

/-- **Hoeffding's exponential moment bound.** For a loss with values in `[0, 1]` at `θ`, a sample
of size `n ≠ 0` drawn from the product of `P` and every real `β`,
`E exp (β (risk − empirical risk)) ≤ exp (β² / (8n))`. -/
theorem integral_exp_mul_risk_sub_empiricalRisk_le (hn : n ≠ 0) (hm : AEMeasurable (ℓ θ) P)
    (hb : ∀ᵐ z ∂P, ℓ θ z ∈ Icc 0 1) (β : ℝ) :
    ∫ S, exp (β * (risk P ℓ θ - empiricalRisk ℓ S θ)) ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      exp (β ^ 2 / (8 * n)) :=
  integral_exp_mul_le_of_hasSubgaussianMGF (hasSubgaussianMGF_risk_sub_empiricalRisk hn hm hb) β

/-- **Hoeffding's exponential moment bound** with the two risks exchanged: for a loss with values
in `[0, 1]` at `θ`, a sample of size `n ≠ 0` drawn from the product of `P` and every real `β`,
`E exp (β (empirical risk − risk)) ≤ exp (β² / (8n))`. -/
theorem integral_exp_mul_empiricalRisk_sub_risk_le (hn : n ≠ 0) (hm : AEMeasurable (ℓ θ) P)
    (hb : ∀ᵐ z ∂P, ℓ θ z ∈ Icc 0 1) (β : ℝ) :
    ∫ S, exp (β * (empiricalRisk ℓ S θ - risk P ℓ θ)) ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      exp (β ^ 2 / (8 * n)) :=
  integral_exp_mul_le_of_hasSubgaussianMGF (hasSubgaussianMGF_empiricalRisk_sub_risk hn hm hb) β

/-- For a jointly measurable loss with values in `[0, 1]`, a finite measure `π` on hypotheses, every
real `β` and every sample `S`, the weight `exp (β (risk − empirical risk on S))` is integrable
against `π`. -/
theorem integrable_exp_mul_risk_sub_empiricalRisk [MeasurableSpace Θ] {π : Measure Θ}
    [IsFiniteMeasure π] (hℓ : Measurable (Function.uncurry ℓ)) (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1)
    (β : ℝ) (S : Fin n → Z) :
    Integrable (fun θ ↦ exp (β * (risk P ℓ θ - empiricalRisk ℓ S θ))) π :=
  integrable_exp_mul_of_mem_Icc (a := -1) (b := 1) ((measurable_risk hℓ).sub
    ((measurable_empiricalRisk hℓ).comp measurable_prodMk_right)).aemeasurable
    (ae_of_all _ fun θ ↦ risk_sub_empiricalRisk_mem_Icc (hb θ) S)

/-- For a jointly measurable loss with values in `[0, 1]`, a finite measure `π` on hypotheses and
every real `β`, the weight `exp (β (risk − empirical risk))` is integrable jointly in the sample,
drawn from the product of `P`, and the hypothesis, drawn from `π`. -/
theorem integrable_exp_mul_risk_sub_empiricalRisk_prod [MeasurableSpace Θ] {π : Measure Θ}
    [IsFiniteMeasure π] (hℓ : Measurable (Function.uncurry ℓ)) (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1)
    (β : ℝ) :
    Integrable (fun p : (Fin n → Z) × Θ ↦ exp (β * (risk P ℓ p.2 - empiricalRisk ℓ p.1 p.2)))
      ((Measure.pi fun _ : Fin n ↦ P).prod π) :=
  integrable_exp_mul_of_mem_Icc (a := -1) (b := 1) (((measurable_risk hℓ).comp measurable_snd).sub
    ((measurable_empiricalRisk hℓ).comp measurable_swap)).aemeasurable
    (ae_of_all _ fun p ↦ risk_sub_empiricalRisk_mem_Icc (hb p.2) p.1)

/-- **Hoeffding's exponential moment bound, averaged over a prior.** For a jointly measurable loss
with values in `[0, 1]`, a probability measure `π` on hypotheses, a sample of size `n ≠ 0` drawn
from the product of `P` and every real `β`, the mean over samples of
`∫ exp (β (risk − empirical risk)) dπ` is at most `exp (β² / (8n))`. -/
theorem integral_integral_exp_mul_risk_sub_empiricalRisk_le [MeasurableSpace Θ] {π : Measure Θ}
    [IsProbabilityMeasure π] (hn : n ≠ 0) (hℓ : Measurable (Function.uncurry ℓ))
    (hb : ∀ θ z, ℓ θ z ∈ Icc 0 1) (β : ℝ) :
    ∫ S, ∫ θ, exp (β * (risk P ℓ θ - empiricalRisk ℓ S θ)) ∂π ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      exp (β ^ 2 / (8 * n)) := by
  rw [integral_integral_swap (integrable_exp_mul_risk_sub_empiricalRisk_prod hℓ hb β)]
  calc _ ≤ ∫ _ : Θ, exp (β ^ 2 / (8 * n)) ∂π :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
          (integrable_const _) (ae_of_all _ fun θ ↦ integral_exp_mul_risk_sub_empiricalRisk_le hn
            hℓ.of_uncurry_left.aemeasurable (ae_of_all _ (hb θ)) β)
    _ = _ := by simp

end TauCeti.PACBayes
