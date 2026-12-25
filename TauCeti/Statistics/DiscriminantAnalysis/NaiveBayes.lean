/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.DiscriminantAnalysis.Posterior
public import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Binary naive Bayes

For conditionally independent Boolean features, the log odds of the class label are affine
in the indicators of the features. `isRegressionFunction_sigmoid_naiveBayes` gives the
posterior with explicit weights and intercept. It allows any finite type of coordinates,
including the empty type, when the posterior is just the prior.

The proof uses the product point masses
`TauCeti.Probability.measureReal_pi_bernoulliMeasure_singleton` as densities against counting
measure and applies Bayes' formula in log-odds form.

## References

* C. M. Bishop, *Pattern Recognition and Machine Learning* (2006), §4.2.3,
  (4.81)–(4.82), p. 202.
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.Statistics.DiscriminantAnalysis

variable {ι : Type*} [Fintype ι]

private theorem naiveBayes_log_odds {p : unitInterval} (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) (θ : Bool → ι → unitInterval)
    (hθ₀ : ∀ b j, 0 < (θ b j : ℝ)) (hθ₁ : ∀ b j, (θ b j : ℝ) < 1) (x : ι → Bool) :
    (∑ j, if x j then
        log ((θ true j : ℝ) * (1 - θ false j) / ((θ false j : ℝ) * (1 - θ true j))) else 0) +
      (log ((p : ℝ) / (1 - p)) + ∑ j, log ((1 - (θ true j : ℝ)) / (1 - θ false j))) =
      log (p * ∏ j, if x j then (θ true j : ℝ) else 1 - θ true j) -
        log ((1 - p) * ∏ j, if x j then (θ false j : ℝ) else 1 - θ false j) := by
  have hpos (b : Bool) (j : ι) : 0 < if x j then (θ b j : ℝ) else 1 - θ b j := by
    cases x j <;> simp [hθ₀, sub_pos.mpr (hθ₁ b j)]
  rw [log_mul hp₀.ne' (Finset.prod_pos fun j _ ↦ hpos true j).ne',
    log_mul (sub_pos.mpr hp₁).ne' (Finset.prod_pos fun j _ ↦ hpos false j).ne',
    log_prod (fun j _ ↦ (hpos true j).ne'), log_prod (fun j _ ↦ (hpos false j).ne'),
    log_div hp₀.ne' (sub_pos.mpr hp₁).ne']
  have hterm (j : ι) :
      (if x j then
        log ((θ true j : ℝ) * (1 - θ false j) / ((θ false j : ℝ) * (1 - θ true j))) else 0) +
          log ((1 - (θ true j : ℝ)) / (1 - θ false j)) =
        log (if x j then (θ true j : ℝ) else 1 - θ true j) -
          log (if x j then (θ false j : ℝ) else 1 - θ false j) := by
    have h₀ := hθ₀ false j
    have h₁ := hθ₀ true j
    have h₀' := sub_pos.mpr (hθ₁ false j)
    have h₁' := sub_pos.mpr (hθ₁ true j)
    cases x j <;>
      simp (disch := positivity) only [Bool.false_eq_true, ite_false, ite_true, zero_add,
        log_div, log_mul]; ring
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ ↦ hterm j
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  linarith

/-- **Binary naive Bayes.** With an interior prior and interior Bernoulli parameters,
conditionally independent Boolean features have a logistic posterior. The coefficient of
feature `j` is the log of the ratio of its class odds, and the intercept includes the
log-likelihood ratio of the all-false feature vector. -/
theorem isRegressionFunction_sigmoid_naiveBayes (p : unitInterval) (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) (θ : Bool → ι → unitInterval) (hθ₀ : ∀ b j, 0 < (θ b j : ℝ))
    (hθ₁ : ∀ b j, (θ b j : ℝ) < 1) :
    IsRegressionFunction
      (classModel p fun b ↦ Measure.pi fun j ↦ bernoulliMeasure true false (θ b j))
      (fun x ↦ sigmoid ((∑ j, if x j then
          log ((θ true j : ℝ) * (1 - θ false j) / ((θ false j : ℝ) * (1 - θ true j))) else 0) +
        (log ((p : ℝ) / (1 - p)) + ∑ j, log ((1 - (θ true j : ℝ)) / (1 - θ false j))))) := by
  let f (b : Bool) (x : ι → Bool) : ℝ := ∏ j, if x j then (θ b j : ℝ) else 1 - θ b j
  have hf (b : Bool) (x : ι → Bool) : 0 < f b x := by
    apply Finset.prod_pos
    intro j _
    cases x j <;> simp [hθ₀, sub_pos.mpr (hθ₁ b j)]
  have hQ (b : Bool) :
      (Measure.pi fun j ↦ bernoulliMeasure true false (θ b j)) =
        Measure.count.withDensity (fun x ↦ ENNReal.ofReal (f b x)) := by
    apply Measure.ext_of_singleton
    intro x
    rw [withDensity_apply _ (measurableSet_singleton _), lintegral_singleton]
    simp only [Measure.count_singleton, mul_one]
    dsimp only [f]
    rw [← TauCeti.Probability.measureReal_pi_bernoulliMeasure_singleton (θ b) x]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  simp_rw [naiveBayes_log_odds hp₀ hp₁ θ hθ₀ hθ₁]
  exact isRegressionFunction_sigmoid_log_sub_log hp₀ hp₁
    (measurable_of_finite (f false)) (measurable_of_finite (f true))
    (.of_forall (hf false)) (.of_forall (hf true)) (hQ false) (hQ true)

end TauCeti.Statistics.DiscriminantAnalysis
