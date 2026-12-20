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
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Distributions.Tilted
import TauCeti.Statistics.Sufficiency.Factorization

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

/-- Tilting a centered Gaussian sample by its mean shifts each coordinate by the
variance times the natural parameter divided by the sample size. -/
theorem exponentialFamilyMeasure_finiteMean_gaussianSample (v : ℝ≥0) (η : ℝ) :
    exponentialFamilyMeasure (Measure.pi fun _ : ι ↦ gaussianReal 0 v) (finiteMean ℝ) η =
      Measure.pi fun _ : ι ↦ gaussianReal (v * (η / Fintype.card ι)) v := by
  have h := Measure.pi_tilted (fun _ : ι ↦ gaussianReal 0 v)
    (f := fun _ x ↦ (η / Fintype.card ι) * x) (fun _ ↦ by fun_prop)
  simp only [Probability.gaussianReal_tilted_mul, zero_add, ← Finset.mul_sum] at h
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
  rw [exponentialFamilyMeasure_finiteMean_gaussianSample, mul_div_cancel_right₀ _ (by positivity),
    mul_div_cancel₀ _ (by exact_mod_cast hv)]

private theorem gaussianSample_zero_var (m : ℝ) :
    (Measure.pi fun _ : ι ↦ gaussianReal m 0) = Measure.dirac (fun _ ↦ m) := by
  simp only [gaussianReal_zero_var, ← Measure.infinitePi_eq_pi, Measure.infinitePi_dirac]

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
    simpa only [gaussianSample_zero_var, integral_dirac, ae_dirac_eq, Filter.eventually_pure]
      using (hzero m).2
  have hN : Set.univ ⊆ naturalParameterSpace (Measure.pi fun _ : ι ↦ gaussianReal 0 v)
      (finiteMean ℝ) := by
    intro η _
    by_contra hη
    have h := exponentialFamilyMeasure_of_notMem hη
    rw [exponentialFamilyMeasure_finiteMean_gaussianSample] at h
    exact NeZero.ne _ h
  have hc := isCompleteStatistic_exponentialFamilyMeasure _ _ (by simp) hN
  rw [gaussianSample_eq_exponentialFamilyMeasure hv]
  refine (isCompleteStatistic_iff.mp hc) g hg ?_ ⟨_, Set.mem_univ _⟩
  intro η
  rw [exponentialFamilyMeasure_finiteMean_gaussianSample]
  exact hzero _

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
    rw [gaussianSample_zero_var]
    simp [Filter.EventuallyEq,
      finiteMean_eq_inv_smul_sum, ← Nat.cast_smul_eq_nsmul ℝ]
  let μ := Measure.pi fun _ : ι ↦ gaussianReal 0 v
  let η (m : ℝ) := m / v * Fintype.card ι
  let Z (m : ℝ) := ∫ x, Real.exp ⟪η m, finiteMean ℝ x⟫ ∂μ
  let g (m t : ℝ) := Real.exp ⟪η m, t⟫ / Z m
  have hg (m : ℝ) : Measurable (g m) ∧ ∀ t, 0 ≤ g m t := by
    have hZ : 0 ≤ Z m := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    exact ⟨by unfold g; fun_prop, fun _ ↦ div_nonneg (Real.exp_pos _).le hZ⟩
  refine isSufficientStatistic_of_exists_factorization _ μ (fun m ↦ g m ∘ finiteMean ℝ)
    ?_ _ hT g (fun _ ↦ 1) hg measurable_const (by simp)
  intro m
  refine hasDensity_def.mpr ⟨(hg m).1.comp hT, Filter.Eventually.of_forall fun x ↦
    (hg m).2 (finiteMean ℝ x), ?_⟩
  rw [gaussianSample_eq_exponentialFamilyMeasure hv, exponentialFamilyMeasure_def, Measure.tilted]
  simp only [g, Z, η, μ, Function.comp_def]

/-- **Gaussian Lehmann–Scheffé theorem.** For any known variance, the mean of a nonempty
Gaussian sample is a uniformly minimum variance unbiased estimator of the population mean. -/
theorem isMinimumVarianceUnbiasedEstimator_finiteMean_gaussianSample [Nonempty ι] (v : ℝ≥0) :
    IsMinimumVarianceUnbiasedEstimator (fun m ↦ Measure.pi fun _ : ι ↦ gaussianReal m v)
      (finiteMean ℝ) id := by
  have hs := isSufficientStatistic_finiteMean_gaussianSample (ι := ι) v
  have h₂ (m : ℝ) : MemLp (finiteMean ℝ) 2 (Measure.pi fun _ : ι ↦ gaussianReal m v) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).finiteMean_pi
  refine isMinimumVarianceUnbiasedEstimator_of_isCompleteStatistic hs
    (isCompleteStatistic_finiteMean_gaussianSample v) measurable_id
    (.mk hs.measurable (fun m ↦ (h₂ m).integrable (by norm_num)) ?_) h₂
  intro m
  exact (integral_finiteMean_pi (ι := ι)
    ((memLp_id_gaussianReal' 2 (by norm_num)).integrable (by norm_num))).trans
      integral_id_gaussianReal

end TauCeti
