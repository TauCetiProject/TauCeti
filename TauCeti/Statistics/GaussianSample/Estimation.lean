/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Statistics.Estimation.RaoBlackwell
public import TauCeti.Statistics.ExponentialFamily.Completeness
public import TauCeti.Probability.Moments.Sample.Mean
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Constructions.Pi.Dirac
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Distributions.Tilted
import TauCeti.Statistics.ExponentialFamily.Sufficiency

/-!
# Optimal unbiased estimation of a Gaussian mean

For independent Gaussian observations with a common unknown mean and known variance,
the sample mean is complete and sufficient. For a nonempty sample, Lehmann–Scheffé makes
it uniformly minimum variance among square-integrable unbiased estimators of the mean.

For positive variance, the natural parameter is the sample size times the population mean
divided by the variance. The product tilt formula `MeasureTheory.Measure.pi_tilted` and
`TauCeti.Probability.gaussianReal_tilted_mul` identify this exponential family. At zero
variance the sample is deterministic and the mean recovers the entire observation.

## References

* M. J. Schervish, *Theory of Statistics* (1995), Theorems 2.21, 2.74 and 5.5.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- Tilting a product of independent Gaussian laws by the sample mean shifts each coordinate mean
by its variance times the natural parameter divided by the sample size. -/
theorem exponentialFamilyMeasure_pi_gaussianReal_finiteMean (m : ι → ℝ) (v : ι → ℝ≥0) (η : ℝ) :
    exponentialFamilyMeasure (Measure.pi fun i : ι ↦ gaussianReal (m i) (v i)) (finiteMean ℝ) η =
      Measure.pi fun i : ι ↦ gaussianReal (m i + v i * (η / Fintype.card ι)) (v i) := by
  have h := Measure.pi_tilted (fun i : ι ↦ gaussianReal (m i) (v i))
    (f := fun _ x ↦ (η / Fintype.card ι) * x) (fun _ ↦ by fun_prop)
  simp only [Probability.gaussianReal_tilted_mul, ← Finset.mul_sum] at h
  rw [exponentialFamilyMeasure_def, h]
  congr 1
  funext x
  rw [Real.inner_apply, finiteMean_eq_inv_smul_sum, smul_eq_mul]
  ring

private theorem gaussianSample_eq_exponentialFamilyMeasure [Nonempty ι]
    {v : ℝ≥0} (hv : v ≠ 0) (m : ℝ) :
    (Measure.pi fun _ : ι ↦ gaussianReal m v) =
      exponentialFamilyMeasure (Measure.pi fun _ : ι ↦ gaussianReal 0 v)
        (finiteMean ℝ) (m / v * Fintype.card ι) := by
  rw [exponentialFamilyMeasure_pi_gaussianReal_finiteMean (fun _ ↦ 0) (fun _ ↦ v),
    mul_div_cancel_right₀ _ (by positivity), mul_div_cancel₀ _ (by exact_mod_cast hv)]
  simp only [zero_add]

end TauCeti

namespace NNReal

open TauCeti

variable {ι : Type*} [Fintype ι]

/-- The sample mean is complete in the Gaussian location model with known variance. -/
theorem isCompleteStatistic_finiteMean_gaussianSample (v : ℝ≥0) :
    IsCompleteStatistic (fun m ↦ Measure.pi fun _ : ι ↦ gaussianReal m v) (finiteMean ℝ) := by
  rw [isCompleteStatistic_iff]
  intro g hg hzero m
  rcases isEmpty_or_nonempty ι with hι | hι
  · simpa only [Measure.pi_of_empty _ (0 : ι → ℝ), integral_dirac, ae_dirac_eq,
      Filter.eventually_pure] using (hzero m).2
  by_cases hv : v = 0
  · subst v
    simpa only [gaussianReal_zero_var, Measure.pi_dirac, integral_dirac, ae_dirac_eq,
      Filter.eventually_pure] using (hzero m).2
  have hN : Set.univ ⊆ naturalParameterSpace (Measure.pi fun _ : ι ↦ gaussianReal 0 v)
      (finiteMean ℝ) := by
    intro η _
    by_contra hη
    have h := exponentialFamilyMeasure_of_notMem hη
    rw [exponentialFamilyMeasure_pi_gaussianReal_finiteMean (fun _ ↦ 0) (fun _ ↦ v)] at h
    exact NeZero.ne _ h
  have hc := isCompleteStatistic_exponentialFamilyMeasure _ _ (by simp) hN
  rw [gaussianSample_eq_exponentialFamilyMeasure hv]
  refine (isCompleteStatistic_iff.mp hc) g hg ?_ ⟨_, Set.mem_univ _⟩
  intro η
  rw [exponentialFamilyMeasure_pi_gaussianReal_finiteMean (fun _ ↦ 0) (fun _ ↦ v)]
  simpa only [zero_add] using hzero _

/-- The sample mean is sufficient in the Gaussian location model with known variance. -/
theorem isSufficientStatistic_finiteMean_gaussianSample (v : ℝ≥0) :
    IsSufficientStatistic (fun m ↦ Measure.pi fun _ : ι ↦ gaussianReal m v) (finiteMean ℝ) := by
  have hT : Measurable (finiteMean ℝ : (ι → ℝ) → ℝ) := continuous_finiteMean.measurable
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact (isSufficientStatistic_id _).comp_of_ae_leftInverse hT
      (d := fun _ ↦ 0) measurable_const (fun _ ↦ ae_of_all _ fun _ ↦ Subsingleton.elim _ _)
  by_cases hv : v = 0
  · subst v
    refine (isSufficientStatistic_id _).comp_of_ae_leftInverse hT
      (d := fun m _ ↦ m) (by fun_prop) ?_
    intro m
    simp only [gaussianReal_zero_var, Measure.pi_dirac]
    have hmean : finiteMean ℝ (fun _ : ι ↦ m) = m := by
      rw [finiteMean_def]
      exact Finset.centerMass_const (by simp) m
    simp [Filter.EventuallyEq, hmean]
  exact (Measure.pi fun _ : ι ↦ gaussianReal 0 v).isSufficientStatistic_exponentialFamilyMeasure
    hT (fun m ↦ m / v * Fintype.card ι)
    (gaussianSample_eq_exponentialFamilyMeasure hv)

/-- **Gaussian Lehmann–Scheffé theorem.** For any known variance, the mean of a nonempty
Gaussian sample is a uniformly minimum variance unbiased estimator of the population mean. -/
theorem isMinimumVarianceUnbiasedEstimator_finiteMean_gaussianSample [Nonempty ι] (v : ℝ≥0) :
    IsMinimumVarianceUnbiasedEstimator (fun m ↦ Measure.pi fun _ : ι ↦ gaussianReal m v)
      (finiteMean ℝ) id := by
  have hs := v.isSufficientStatistic_finiteMean_gaussianSample (ι := ι)
  have h₂ (m : ℝ) : MemLp (finiteMean ℝ) 2 (Measure.pi fun _ : ι ↦ gaussianReal m v) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).finiteMean_pi
  refine isMinimumVarianceUnbiasedEstimator_of_isCompleteStatistic hs
    v.isCompleteStatistic_finiteMean_gaussianSample measurable_id
    (.mk hs.measurable (fun m ↦ (h₂ m).integrable (by norm_num)) ?_) h₂
  intro m
  exact (integral_finiteMean_pi (ι := ι)
    ((memLp_id_gaussianReal' 2 (by norm_num)).integrable (by norm_num))).trans
      integral_id_gaussianReal

end NNReal
