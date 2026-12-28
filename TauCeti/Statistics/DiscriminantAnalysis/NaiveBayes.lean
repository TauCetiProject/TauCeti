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

No feature parameter can be `0` or `1` in one class alone:
`eq_zero_iff_and_eq_one_iff_of_isRegressionFunction_naiveBayes` shows that, for an interior prior,
a posterior avoiding the values `0` and `1`, such as a sigmoid, forces a feature parameter to be
`0`, or `1`, in both classes as soon as it is in one.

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

/-- **Deterministic features in binary naive Bayes.** If a posterior probability of `true` for
conditionally independent Boolean features and an interior prior never takes the values `0` and
`1`, then for each feature, its parameter is `0` in one class exactly when it is `0` in the other,
and likewise for `1`. So no sigmoid of a score is a posterior when a feature is almost surely
constant in one class but not in the other. -/
theorem eq_zero_iff_and_eq_one_iff_of_isRegressionFunction_naiveBayes
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {θ : Bool → ι → unitInterval}
    {η : (ι → Bool) → ℝ}
    (h : IsRegressionFunction
      (classModel p fun b ↦ Measure.pi fun j ↦ bernoulliMeasure true false (θ b j)) η)
    (h₀ : ∀ x, η x ≠ 0) (h₁ : ∀ x, η x ≠ 1) (j : ι) :
    (θ true j = 0 ↔ θ false j = 0) ∧ (θ true j = 1 ↔ θ false j = 1) := by
  let Q (b : Bool) : Measure (ι → Bool) :=
    Measure.pi fun j ↦ bernoulliMeasure true false (θ b j)
  have hnull {A : Set (ι → Bool)} : Q true A = 0 ↔ Q false A = 0 :=
    ⟨fun hA ↦ absolutelyContinuous_true_of_isRegressionFunction_ne_zero hp₁ h h₀ hA,
      fun hA ↦ absolutelyContinuous_false_of_isRegressionFunction_ne_one hp₀ h h₁ hA⟩
  -- the features with coordinate `j` true carry the mass `θ b j` under class `b`
  have hA : MeasurableSet {x : ι → Bool | x j = true} :=
    measurableSet_eq_fun (measurable_pi_apply j) measurable_const
  have hmass (b : Bool) : (Q b).real {x | x j = true} = θ b j :=
    TauCeti.Probability.measureReal_pi_bernoulliMeasure_eval_eq_true (θ b) j
  have hzero (b : Bool) : Q b {x | x j = true} = 0 ↔ θ b j = 0 := by
    rw [← measureReal_eq_zero_iff, hmass, Set.Icc.coe_eq_zero]
  have hone (b : Bool) : Q b {x | x j = true}ᶜ = 0 ↔ θ b j = 1 := by
    rw [← measureReal_eq_zero_iff, measureReal_compl hA, hmass, probReal_univ, sub_eq_zero,
      eq_comm, Set.Icc.coe_eq_one]
  exact ⟨(hzero true).symm.trans (hnull.trans (hzero false)),
    (hone true).symm.trans (hnull.trans (hone false))⟩

end TauCeti.Statistics.DiscriminantAnalysis
