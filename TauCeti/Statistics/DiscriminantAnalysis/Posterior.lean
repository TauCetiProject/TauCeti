/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Statistics.DiscriminantAnalysis.Basic
public import TauCeti.Statistics.Learning.Risk.RegressionFunction
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Posterior probabilities from class densities

When both prior-weighted class densities are positive almost everywhere, the sigmoid of
the difference of their logs is a posterior probability of `true`. This form of Bayes' formula
applies both to continuous densities and to mass functions with respect to counting measure.
The posterior is specified by its integrals against the feature marginal, not by conditioning
on individual features.

Some positivity is needed. With an interior prior, a posterior that avoids the values `0` and `1`,
as every sigmoid does, makes the two class measures mutually absolutely continuous
(`absolutelyContinuous_false_of_isRegressionFunction_ne_one` and
`absolutelyContinuous_true_of_isRegressionFunction_ne_zero`). A prior of `1` with a nonzero `true`
class admits no posterior avoiding `1`, and a prior of `0` with a nonzero `false` class admits none
avoiding `0` (`not_isRegressionFunction_classModel_one_of_ne_one` and
`not_isRegressionFunction_classModel_zero_of_ne_zero`), so neither admits a sigmoid posterior.

## References

* C. M. Bishop, *Pattern Recognition and Machine Learning* (2006), §4.2, (4.57)–(4.58).
-/

public section

open MeasureTheory Real
open scoped ENNReal

namespace TauCeti.Statistics.DiscriminantAnalysis

variable {X : Type*} [MeasurableSpace X]

/-- **Bayes' formula in log-odds form.** If the two class measures admit measurable real
densities positive almost everywhere with respect to a common measure, and both prior weights
are positive, the sigmoid of the log ratio of the weighted densities is a regression function. -/
theorem isRegressionFunction_sigmoid_log_sub_log {p : unitInterval} (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) {Q : Bool → Measure X} [IsFiniteMeasure (classModel p Q)]
    {μ : Measure X} {f₀ f₁ : X → ℝ} (hf₀ : Measurable f₀) (hf₁ : Measurable f₁)
    (h₀ : ∀ᵐ x ∂μ, 0 < f₀ x) (h₁ : ∀ᵐ x ∂μ, 0 < f₁ x)
    (hQ₀ : Q false = μ.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)))
    (hQ₁ : Q true = μ.withDensity (fun x ↦ ENNReal.ofReal (f₁ x))) :
    IsRegressionFunction (classModel p Q)
      (fun x ↦ sigmoid (log (p * f₁ x) - log ((1 - p) * f₀ x))) := by
  refine ⟨continuous_sigmoid.measurable.comp
    (((measurable_const.mul hf₁).log).sub (measurable_const.mul hf₀).log),
    fun x ↦ ⟨sigmoid_nonneg _, sigmoid_le_one _⟩, ?_⟩
  intro A hA
  -- Write both the positive-label mass and the marginal using the weighted densities.
  let a := (unitInterval.toNNReal p : ℝ≥0∞) • (fun x ↦ ENNReal.ofReal (f₁ x))
  let b := (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) •
    (fun x ↦ ENNReal.ofReal (f₀ x))
  have ha : Measurable a := hf₁.ennreal_ofReal.const_smul _
  have hb : Measurable b := hf₀.ennreal_ofReal.const_smul _
  have hat (x : X) : a x < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  have hbt (x : X) : b x < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  have hpos : unitInterval.toNNReal p • Q true = μ.withDensity a := by
    rw [hQ₁, ← Measure.coe_nnreal_smul, ← withDensity_smul _ hf₁.ennreal_ofReal]
  have hneg : unitInterval.toNNReal (unitInterval.symm p) • Q false = μ.withDensity b := by
    rw [hQ₀, ← Measure.coe_nnreal_smul, ← withDensity_smul _ hf₀.ennreal_ofReal]
  have hmass : (classModel p Q).real (A ×ˢ {true}) = (μ.withDensity a).real A := by
    rw [← hpos, measureReal_def, classModel_prod_true, measureReal_def,
      Measure.coe_nnreal_smul_apply]
  rw [hmass, map_fst_classModel, hpos, hneg, ← withDensity_add_left ha,
    withDensity_real_apply_eq_integral ha.aemeasurable.restrict
      (.of_forall fun x _ ↦ hat x) hA.nullMeasurableSet,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (ha.add hb)
      (.of_forall fun x ↦ ENNReal.add_lt_top.mpr ⟨hat x, hbt x⟩) _ hA]
  -- Multiplying the posterior by the marginal density recovers the first summand.
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae h₀, ae_restrict_of_ae h₁] with x hx₀ hx₁
  have hpx := mul_pos hp₀ hx₁
  have hqx := mul_pos (sub_pos.mpr hp₁) hx₀
  rw [Pi.add_apply, ENNReal.toReal_add (hat x).ne (hbt x).ne, smul_eq_mul,
    ← log_div hpx.ne' hqx.ne', sigmoid_log (div_pos hpx hqx)]
  simp only [a, b, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, ENNReal.toReal_ofReal hx₀.le,
    ENNReal.toReal_ofReal hx₁.le]
  field_simp
  ring

/-- If a posterior probability of `true` never takes the value `1` and the prior on `true` is
positive, the `true` class is absolutely continuous with respect to the `false` class. So no such
posterior, in particular no sigmoid of a score, exists when some set is charged by the `true`
class but not by the `false` class. -/
theorem absolutelyContinuous_false_of_isRegressionFunction_ne_one {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) {Q : Bool → Measure X} [IsFiniteMeasure (classModel p Q)] {η : X → ℝ}
    (h : IsRegressionFunction (classModel p Q) η) (hη : ∀ x, η x ≠ 1) :
    Q true ≪ Q false := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hfalse ↦ ?_
  by_contra htrue
  have hp : (unitInterval.toNNReal p : ℝ≥0∞) ≠ 0 := by
    simpa [← NNReal.coe_eq_zero] using hp₀.ne'
  obtain ⟨x, -, hx⟩ := h.exists_mem_eq_one hA
    (by rw [classModel_prod_true]; exact mul_ne_zero hp htrue)
    (by rw [classModel_prod_false, hfalse, mul_zero])
  exact hη x hx

/-- If a posterior probability of `true` never takes the value `0` and the prior on `false` is
positive, the `false` class is absolutely continuous with respect to the `true` class. So no such
posterior, in particular no sigmoid of a score, exists when some set is charged by the `false`
class but not by the `true` class. -/
theorem absolutelyContinuous_true_of_isRegressionFunction_ne_zero {p : unitInterval}
    (hp₁ : (p : ℝ) < 1) {Q : Bool → Measure X} [IsFiniteMeasure (classModel p Q)] {η : X → ℝ}
    (h : IsRegressionFunction (classModel p Q) η) (hη : ∀ x, η x ≠ 0) :
    Q false ≪ Q true := by
  refine Measure.AbsolutelyContinuous.mk fun A hA htrue ↦ ?_
  by_contra hfalse
  have hp : (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ≠ 0 := by
    simpa [← NNReal.coe_eq_zero, sub_eq_zero] using hp₁.ne'
  obtain ⟨x, -, hx⟩ := h.exists_mem_eq_zero hA
    (by rw [classModel_prod_false]; exact mul_ne_zero hp hfalse)
    (by rw [classModel_prod_true, htrue, mul_zero])
  exact hη x hx

/-- With prior `1` on a nonzero `true` class, the posterior probability of `true` is `1` almost
everywhere, so no function avoiding the value `1`, such as a sigmoid of a score, is a
posterior. -/
theorem not_isRegressionFunction_classModel_one_of_ne_one {Q : Bool → Measure X}
    [IsFiniteMeasure (classModel 1 Q)] (hQ : Q true ≠ 0) {η : X → ℝ} (hη : ∀ x, η x ≠ 1) :
    ¬ IsRegressionFunction (classModel 1 Q) η := by
  intro h
  obtain ⟨x, -, hx⟩ := h.exists_mem_eq_one MeasurableSet.univ (by simpa using hQ) (by simp)
  exact hη x hx

/-- With prior `0` on `true` and a nonzero `false` class, the posterior probability of `true` is
`0` almost everywhere, so no function avoiding the value `0`, such as a sigmoid of a score, is a
posterior. -/
theorem not_isRegressionFunction_classModel_zero_of_ne_zero {Q : Bool → Measure X}
    [IsFiniteMeasure (classModel 0 Q)] (hQ : Q false ≠ 0) {η : X → ℝ} (hη : ∀ x, η x ≠ 0) :
    ¬ IsRegressionFunction (classModel 0 Q) η := by
  intro h
  obtain ⟨x, -, hx⟩ := h.exists_mem_eq_zero MeasurableSet.univ (by simpa using hQ) (by simp)
  exact hη x hx

end TauCeti.Statistics.DiscriminantAnalysis
