/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.DiscriminantAnalysis.Gaussian
public import TauCeti.Statistics.Learning.Risk.BayesClassifier

/-!
# Bayes rules of logistic posteriors

If the posterior probability of the label `true` is the sigmoid `σ (s x)` of a real score `s`,
its plug-in rule `bayesClassifier` thresholds `σ (s x)` at one half, that is, it predicts `true`
exactly where `0 ≤ s x` (`bayesClassifier_sigmoid`). By the Bayes classifier theorem
`classificationError_bayesClassifier_le` this sign rule has the least classification error
among all classifiers (`classificationError_decide_le_of_isRegressionFunction_sigmoid`).

Applied to the Gaussian posteriors of discriminant analysis this describes the optimal
classifiers of the two Gaussian models:

* for two nondegenerate Gaussian classes, the rule predicting `true` where the quadratic
  discriminant score `qdaScore` is nonnegative is optimal
  (`classificationError_decide_qdaScore_le`); its decision boundary is the zero set of
  `qdaScore`;
* for a common positive definite covariance `S`, the rule predicting `true` on the set
  `0 ≤ ⟪S⁻¹ (μ₁ - μ₀), x⟫ + w₀` is optimal (`classificationError_decide_inner_add_le`). The
  prior enters only the offset `w₀`, and for distinct means the normal vector `S⁻¹ (μ₁ - μ₀)`
  is nonzero because `S⁻¹` is invertible, so this set is a closed half-space.

## References

* C. M. Bishop, *Pattern Recognition and Machine Learning* (2006), §4.2.1, pp. 198–199.
* L. Devroye, L. Györfi, G. Lugosi, *A Probabilistic Theory of Pattern Recognition*
  (1996), Theorem 2.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped RealInnerProductSpace

namespace TauCeti.Statistics.DiscriminantAnalysis

section Logistic

variable {X : Type*}

/-- The plug-in rule of a logistic posterior `σ (s x)` predicts `true` exactly where the score
`s x` is nonnegative. -/
theorem bayesClassifier_sigmoid (s : X → ℝ) :
    bayesClassifier (fun x ↦ sigmoid (s x)) = fun x ↦ decide (0 ≤ s x) := by
  funext x
  rw [Bool.eq_iff_iff, bayesClassifier_eq_true_iff, decide_eq_true_iff, one_div, ← sigmoid_zero,
    sigmoid_le_iff]

variable [MeasurableSpace X] {P : Measure (X × Bool)} [IsFiniteMeasure P] {s : X → ℝ}

/-- **The Bayes rule of a logistic posterior.** If `σ (s x)` is a posterior probability of
`true`, then predicting `true` exactly where `0 ≤ s x` has classification error at most that of
any classifier. -/
theorem classificationError_decide_le_of_isRegressionFunction_sigmoid
    (hs : IsRegressionFunction P fun x ↦ sigmoid (s x)) (g : X → Bool) :
    classificationError P (fun x ↦ decide (0 ≤ s x)) ≤ classificationError P g := by
  simpa only [bayesClassifier_sigmoid] using classificationError_bayesClassifier_le hs g

end Logistic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Bayes rule of quadratic discriminant analysis.** For two nondegenerate Gaussian
classes and an interior prior, predicting `true` exactly where the quadratic discriminant score
is nonnegative has the least classification error among all classifiers. -/
theorem classificationError_decide_qdaScore_le (p : unitInterval) (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) (μ₀ μ₁ : EuclideanSpace ℝ ι) {S₀ S₁ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) (g : EuclideanSpace ℝ ι → Bool) :
    classificationError
        (classModel p fun b ↦ multivariateGaussian (cond b μ₁ μ₀) (cond b S₁ S₀))
        (fun x ↦ decide (0 ≤ qdaScore p μ₀ μ₁ S₀ S₁ x)) ≤
      classificationError
        (classModel p fun b ↦ multivariateGaussian (cond b μ₁ μ₀) (cond b S₁ S₀)) g :=
  classificationError_decide_le_of_isRegressionFunction_sigmoid
    (isRegressionFunction_sigmoid_qdaScore p hp₀ hp₁ μ₀ μ₁ hS₀ hS₁) g

/-- **The Bayes rule of linear discriminant analysis.** For two Gaussian classes with a common
positive definite covariance `S` and an interior prior `p`, predicting `true` exactly where
`0 ≤ ⟪S⁻¹ (μ₁ - μ₀), x⟫ + w₀`, with `w₀ = log (p / (1 - p)) - (⟪μ₁, S⁻¹ μ₁⟫ - ⟪μ₀, S⁻¹ μ₀⟫) / 2`,
has the least classification error among all classifiers. For `μ₀ ≠ μ₁` this region is a closed
half-space. -/
theorem classificationError_decide_inner_add_le (p : unitInterval) (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) (μ₀ μ₁ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (g : EuclideanSpace ℝ ι → Bool) :
    classificationError (classModel p fun b ↦ multivariateGaussian (cond b μ₁ μ₀) S)
        (fun x ↦ decide (0 ≤ ⟪S⁻¹.toEuclideanLin (μ₁ - μ₀), x⟫ + (log ((p : ℝ) / (1 - p)) -
          (⟪μ₁, S⁻¹.toEuclideanLin μ₁⟫ - ⟪μ₀, S⁻¹.toEuclideanLin μ₀⟫) / 2))) ≤
      classificationError (classModel p fun b ↦ multivariateGaussian (cond b μ₁ μ₀) S) g :=
  classificationError_decide_le_of_isRegressionFunction_sigmoid
    (isRegressionFunction_sigmoid_linear p hp₀ hp₁ μ₀ μ₁ hS) g

end TauCeti.Statistics.DiscriminantAnalysis
