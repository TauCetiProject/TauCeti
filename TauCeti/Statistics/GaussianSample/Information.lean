/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Statistics.Estimation.Information
public import TauCeti.Probability.Distributions.Gaussian.PDF
public import TauCeti.Probability.Moments.Sample.Mean

/-!
# Fisher information for Gaussian location

For independent Gaussian observations with common mean `m` and known positive variance `v`, the
location score is the sample mean minus `m`, multiplied by `n / v`. The Fisher information
is `n / v`, so the sample mean attains equality in the information inequality
(Schervish, *Theory of Statistics*, Theorem 5.13).

The calculations use `TauCeti.Probability.log_gaussianPDFReal` and the sample moment
identities `TauCeti.integral_finiteMean_pi` and `TauCeti.variance_finiteMean_pi`.
At zero variance the formal score and information formulas still hold by the zero
conventions for the density and division. They have no density interpretation there.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti

variable {v : ℝ≥0}

/-- For positive variance the Gaussian likelihood is a real Lebesgue density. Applying
`HasDensity.pi` gives the corresponding product likelihood for independent observations. -/
theorem hasDensity_gaussianReal (m : ℝ) (hv : v ≠ 0) :
    HasDensity (gaussianReal m v) volume (gaussianPDFReal m v) := by
  refine ⟨measurable_gaussianPDFReal _ _, ae_of_all _ (gaussianPDFReal_nonneg _ _), ?_⟩
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianPDF_def]

/-- Derivative of the Gaussian log likelihood in the location parameter. -/
theorem hasDerivAt_log_gaussianPDFReal (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    HasDerivAt (fun t ↦ Real.log (gaussianPDFReal t v x)) ((x - m) / v) m := by
  simp_rw [Probability.log_gaussianPDFReal]
  have h := ((((hasDerivAt_id' m).const_sub x).pow 2).div_const (2 * (v : ℝ))).const_sub
    (-Real.log (2 * Real.pi * v) / 2)
  apply h.congr_deriv
  ring

/-- The location score of a single Gaussian observation. -/
theorem likelihoodScore_gaussianReal (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    likelihoodScore (fun t ↦ gaussianPDFReal t v) m x = (x - m) / v := by
  rw [likelihoodScore_def, (hasDerivAt_log_gaussianPDFReal m v x).deriv]

/-- At positive variance the location information is the Gaussian precision. -/
theorem fisherInformation_gaussianReal (m : ℝ) (v : ℝ≥0) :
    fisherInformation (fun t ↦ gaussianReal t v) (fun t ↦ gaussianPDFReal t v) m =
      (v : ℝ)⁻¹ := by
  have h := variance_fun_id_gaussianReal (μ := m) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
  simp_rw [fisherInformation_def, likelihoodScore_gaussianReal, div_pow]
  rw [integral_div, h]
  simp [sq]

variable {ι : Type*} [Fintype ι]

/-- The joint location score is proportional to the centred sample mean. -/
theorem likelihoodScore_gaussianSample (m : ℝ) (v : ℝ≥0) (x : ι → ℝ) :
    likelihoodScore (fun t y ↦ ∏ i, gaussianPDFReal t v (y i)) m x =
      (Fintype.card ι / (v : ℝ)) * (finiteMean ℝ x - m) := by
  rw [likelihoodScore_def]
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianPDFReal_zero_var]
  simp_rw [Real.log_prod fun i _ ↦ (gaussianPDFReal_pos _ _ (x i) hv).ne']
  rw [(HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    hasDerivAt_log_gaussianPDFReal m v (x i)).deriv]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_eq_card_smul_finiteMean (R := ℝ) x]
  simp only [smul_eq_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

variable (ι)

/-- The Fisher information for Gaussian location grows linearly with the sample size. -/
theorem fisherInformation_gaussianSample (m : ℝ) (v : ℝ≥0) :
    fisherInformation (fun t ↦ Measure.pi fun _ : ι ↦ gaussianReal t v)
      (fun t x ↦ ∏ i, gaussianPDFReal t v (x i)) m = Fintype.card ι / (v : ℝ) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [fisherInformation_def, likelihoodScore_def]
  have hL := memLp_id_gaussianReal' (μ := m) (v := v) 2 (by simp)
  have h := variance_finiteMean_pi (ι := ι) hL
  rw [variance_id_gaussianReal, variance_eq_integral (by
    simp only [id_eq]
    exact continuous_finiteMean.measurable.aemeasurable),
    integral_finiteMean_pi (hL.integrable (by norm_num))] at h
  simp only [id_eq, integral_id_gaussianReal] at h
  simp_rw [fisherInformation_def, likelihoodScore_gaussianSample, mul_pow]
  rw [integral_const_mul, h]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  field_simp

/-- **Efficiency of the Gaussian sample mean.** For a nonempty sample and positive known
variance, the squared derivative of its expectation equals its variance times the Fisher
information of the sample. -/
theorem sq_deriv_integral_finiteMean_eq_variance_mul_fisherInformation_gaussianSample
    [Nonempty ι] (m : ℝ) (hv : v ≠ 0) :
    (deriv (fun t ↦ ∫ x, finiteMean ℝ x ∂Measure.pi fun _ : ι ↦ gaussianReal t v) m) ^ 2 =
      variance (finiteMean ℝ) (Measure.pi fun _ : ι ↦ gaussianReal m v) *
        fisherInformation (fun t ↦ Measure.pi fun _ : ι ↦ gaussianReal t v)
          (fun t x ↦ ∏ i, gaussianPDFReal t v (x i)) m := by
  have hL (t : ℝ) := memLp_id_gaussianReal' (μ := t) (v := v) 2 (by simp)
  have hmean (t : ℝ) :
      ∫ x, finiteMean ℝ x ∂(Measure.pi fun _ : ι ↦ gaussianReal t v) = t := by
    simpa only [id_eq, integral_id_gaussianReal] using
      integral_finiteMean_pi (ι := ι) ((hL t).integrable (by norm_num))
  have hvar := variance_finiteMean_pi (ι := ι) (hL m)
  simp only [variance_id_gaussianReal, id_eq] at hvar
  simp_rw [hmean, deriv_id'', hvar, fisherInformation_gaussianSample]
  field_simp

end TauCeti
