/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Statistics.DiscriminantAnalysis.Posterior

/-!
# Gaussian discriminant analysis

For two nondegenerate Gaussian classes with positive prior weights, `qdaScore` gives the
log odds of the label `true`. The determinant term accounts for the different normalizations
of the two densities.
`isRegressionFunction_sigmoid_qdaScore` identifies the posterior using
`TauCeti.Probability.multivariateGaussian_eq_withDensity` and Bayes' formula.

For a common covariance the quadratic terms cancel: `isRegressionFunction_sigmoid_linear`
gives the resulting logistic model with the inverse-covariance weighted difference of means
as its weight vector.

Neither covariance can be degenerate on its own:
`posDef_iff_posDef_of_isRegressionFunction` shows that, for an interior prior, a posterior avoiding
the values `0` and `1`, such as a sigmoid, forces both covariances to be positive definite as soon
as one is, since a degenerate Gaussian law is singular with respect to Lebesgue measure.

## References

* C. M. Bishop, *Pattern Recognition and Machine Learning* (2006), §4.2.1, (4.64)–(4.67)
  and the discussion following (4.70), pp. 198–199.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped RealInnerProductSpace

namespace TauCeti.Statistics.DiscriminantAnalysis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The quadratic discriminant score for prior `p` on `true`, with means `μ₀`, `μ₁` and
covariances `S₀`, `S₁` indexed by `false`, `true` respectively. For positive definite
covariances and an interior prior, a positive score favors `true`. -/
def qdaScore (p : unitInterval) (μ₀ μ₁ : EuclideanSpace ℝ ι) (S₀ S₁ : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  log ((p : ℝ) / (1 - p)) - (log S₁.det - log S₀.det) / 2 -
    ⟪x - μ₁, S₁⁻¹.toEuclideanLin (x - μ₁)⟫ / 2 + ⟪x - μ₀, S₀⁻¹.toEuclideanLin (x - μ₀)⟫ / 2

/-- The score is the prior log odds corrected by the log determinants and the squared
Mahalanobis distances to the two means. -/
theorem qdaScore_def (p : unitInterval) (μ₀ μ₁ : EuclideanSpace ℝ ι) (S₀ S₁ : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    qdaScore p μ₀ μ₁ S₀ S₁ x =
      log ((p : ℝ) / (1 - p)) - (log S₁.det - log S₀.det) / 2 -
        ⟪x - μ₁, S₁⁻¹.toEuclideanLin (x - μ₁)⟫ / 2 + ⟪x - μ₀, S₀⁻¹.toEuclideanLin (x - μ₀)⟫ / 2 :=
  (rfl)

/-- The score is the difference of the logs of the prior-weighted Gaussian densities.
For this identity of expressions the matrices need only have positive determinants. -/
theorem qdaScore_eq_log_sub_log {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (μ₀ μ₁ : EuclideanSpace ℝ ι) {S₀ S₁ : Matrix ι ι ℝ} (h₀ : 0 < S₀.det) (h₁ : 0 < S₁.det)
    (x : EuclideanSpace ℝ ι) :
    qdaScore p μ₀ μ₁ S₀ S₁ x = log (p * multivariateGaussianPDFReal μ₁ S₁ x) -
      log ((1 - p) * multivariateGaussianPDFReal μ₀ S₀ x) := by
  have hq := sub_pos.mpr hp₁
  rw [qdaScore_def, log_div hp₀.ne' hq.ne']
  simp (disch := positivity) only [multivariateGaussianPDFReal_def, log_mul, log_exp, log_rpow]
  ring

/-- **Quadratic discriminant analysis.** For positive definite class covariances and an
interior prior, the sigmoid of the quadratic score gives the posterior probability of `true`. -/
theorem isRegressionFunction_sigmoid_qdaScore (p : unitInterval) (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) (μ₀ μ₁ : EuclideanSpace ℝ ι) {S₀ S₁ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) :
    IsRegressionFunction
      (classModel p fun b ↦ multivariateGaussian (cond b μ₁ μ₀) (cond b S₁ S₀))
      (fun x ↦ sigmoid (qdaScore p μ₀ μ₁ S₀ S₁ x)) := by
  simp_rw [qdaScore_eq_log_sub_log hp₀ hp₁ μ₀ μ₁ hS₀.det_pos hS₁.det_pos]
  refine isRegressionFunction_sigmoid_log_sub_log hp₀ hp₁
    (measurable_multivariateGaussianPDFReal μ₀ S₀) (measurable_multivariateGaussianPDFReal μ₁ S₁)
    (.of_forall (multivariateGaussianPDFReal_pos hS₀.det_pos μ₀))
    (.of_forall (multivariateGaussianPDFReal_pos hS₁.det_pos μ₁)) (μ := volume) ?_ ?_
  · simpa only [Bool.cond_false, multivariateGaussianPDF_def] using
      multivariateGaussian_eq_withDensity hS₀ μ₀
  · simpa only [Bool.cond_true, multivariateGaussianPDF_def] using
      multivariateGaussian_eq_withDensity hS₁ μ₁

/-- A common symmetric covariance reduces the quadratic score to an affine function. -/
theorem qdaScore_eq_inner_add (p : unitInterval) (μ₀ μ₁ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (x : EuclideanSpace ℝ ι) :
    qdaScore p μ₀ μ₁ S S x = ⟪S⁻¹.toEuclideanLin (μ₁ - μ₀), x⟫ +
      (log ((p : ℝ) / (1 - p)) -
        (⟪μ₁, S⁻¹.toEuclideanLin μ₁⟫ - ⟪μ₀, S⁻¹.toEuclideanLin μ₀⟫) / 2) := by
  have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.inv
  simp only [qdaScore_def, map_sub, inner_sub_left, inner_sub_right]
  rw [← hsymm μ₀ x, ← hsymm μ₁ x, real_inner_comm x (S⁻¹.toEuclideanLin μ₀),
    real_inner_comm x (S⁻¹.toEuclideanLin μ₁)]
  ring

/-- **Linear discriminant analysis.** For an interior prior and a common positive definite
covariance `S`, the posterior is logistic with weight vector `S⁻¹ (μ₁ - μ₀)`. -/
theorem isRegressionFunction_sigmoid_linear (p : unitInterval) (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) (μ₀ μ₁ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    IsRegressionFunction (classModel p fun b ↦ multivariateGaussian (cond b μ₁ μ₀) S)
      (fun x ↦ sigmoid (⟪S⁻¹.toEuclideanLin (μ₁ - μ₀), x⟫ + (log ((p : ℝ) / (1 - p)) -
        (⟪μ₁, S⁻¹.toEuclideanLin μ₁⟫ - ⟪μ₀, S⁻¹.toEuclideanLin μ₀⟫) / 2))) := by
  simpa only [Bool.cond_self, qdaScore_eq_inner_add p μ₀ μ₁ hS.isHermitian] using
    isRegressionFunction_sigmoid_qdaScore p hp₀ hp₁ μ₀ μ₁ hS hS

/-- **Degenerate Gaussian classes.** If a posterior probability of `true` for two Gaussian
classes and an interior prior never takes the values `0` and `1`, the two covariances are positive
definite together. So when exactly one covariance is degenerate, for instance zero, which makes its
class a point mass, no sigmoid of a score, quadratic or not, is a posterior. -/
theorem posDef_iff_posDef_of_isRegressionFunction {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {μ₀ μ₁ : EuclideanSpace ℝ ι} {S₀ S₁ : Matrix ι ι ℝ}
    {η : EuclideanSpace ℝ ι → ℝ}
    (h : IsRegressionFunction
      (classModel p fun b ↦ multivariateGaussian (cond b μ₁ μ₀) (cond b S₁ S₀)) η)
    (h₀ : ∀ x, η x ≠ 0) (h₁ : ∀ x, η x ≠ 1) :
    S₀.PosDef ↔ S₁.PosDef :=
  ⟨fun hS₀ ↦ multivariateGaussian_absolutelyContinuous_volume_iff.mp
      ((absolutelyContinuous_false_of_isRegressionFunction_ne_one hp₀ h h₁).trans
        (multivariateGaussian_absolutelyContinuous hS₀ μ₀)),
    fun hS₁ ↦ multivariateGaussian_absolutelyContinuous_volume_iff.mp
      ((absolutelyContinuous_true_of_isRegressionFunction_ne_zero hp₁ h h₀).trans
        (multivariateGaussian_absolutelyContinuous hS₁ μ₁))⟩

end TauCeti.Statistics.DiscriminantAnalysis
