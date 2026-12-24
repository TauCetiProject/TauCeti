/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Learning.Risk.Calibration
public import TauCeti.Statistics.Learning.Risk.RegressionFunction

/-!
# Surrogate risks and the sign classifier of a real score

A real score `h : X → ℝ` classifies a feature `x` as `true` exactly when `h x > 0`; this is
`signClassifier h`, which predicts `false` at a score `0`. A margin-based surrogate loss
`Φ : ℝ → ℝ` charges `Φ (-y h(x))` at a labelled point `(x, b)` with `y = labelSign b = ±1`. The
surrogate risk `surrogateRisk P Φ h` under a law `P` on `X × Bool` is the lower integral of
`ENNReal.ofReal (Φ (-y h(x)))`, valued in `ℝ≥0∞`: negative values of `Φ` count as `0`, so it is the
expectation of `Φ (-Y h(X))` only for a nonnegative loss (such as the hinge loss), and then a
non-integrable loss has risk `⊤` rather than a junk value.

Given a regression function `η` of `P`, the surrogate risk of a measurable score is the integral,
over the feature marginal, of the conditional surrogate risk
`condSurrogateRisk Φ (η x) (h x) = η(x) Φ(-h(x)) + (1 - η(x)) Φ(h(x))`
(`TauCeti.IsRegressionFunction.surrogateRisk_eq_lintegral`). This reduces comparisons between
surrogate and misclassification risks to pointwise inequalities in `η(x)` and `h(x)`.

## Main definitions

* `TauCeti.signClassifier h`: the classifier `x ↦ decide (0 < h x)` of a real score.
* `TauCeti.surrogateRisk P Φ h`: the surrogate risk `E max(Φ(-Y h(X)), 0)`, with `Y = ±1`;
  for a nonnegative loss this is `E Φ(-Y h(X))`.

## Main results

* `TauCeti.ofReal_classificationError_signClassifier_le_surrogateRisk`: for a measurable margin
  loss at least `1` at nonnegative arguments and a measurable score `h`, the misclassification
  risk of `signClassifier h` is at most the surrogate risk of `h`.
* `TauCeti.IsRegressionFunction.surrogateRisk_eq_lintegral`: for a measurable nonnegative loss
  and a measurable score, the surrogate risk is the integral of the conditional surrogate risk
  against the feature marginal.

## References

* P. L. Bartlett, M. I. Jordan and J. D. McAuliffe, *Convexity, classification, and risk bounds*,
  J. Amer. Statist. Assoc. 101 (2006), 138–156, for the surrogate risk, its conditional form
  and the convention `sign(0) = -1`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {X : Type*}

/-- The classifier of a real score: `true` exactly where the score is positive, so that a score
`0` predicts `false`. -/
noncomputable def signClassifier (h : X → ℝ) (x : X) : Bool := decide (0 < h x)

/-- Unfolding the classifier of a real score. -/
theorem signClassifier_apply (h : X → ℝ) (x : X) : signClassifier h x = decide (0 < h x) :=
  (rfl)

variable {h : X → ℝ} {x : X}

/-- The classifier of a score predicts `true` exactly where the score is positive. -/
@[simp]
theorem signClassifier_eq_true_iff : signClassifier h x = true ↔ 0 < h x := by
  rw [signClassifier_apply, decide_eq_true_iff]

/-- The classifier of a score predicts `false` exactly where the score is at most `0`. -/
@[simp]
theorem signClassifier_eq_false_iff : signClassifier h x = false ↔ h x ≤ 0 := by
  rw [← Bool.eq_false_eq_not_eq_true, signClassifier_eq_true_iff, not_lt]

/-- Where the classifier of a score `h` predicts the wrong label `b`, the margin
`labelSign b * h x` is at most `0`. -/
theorem labelSign_mul_nonpos_of_signClassifier_ne {b : Bool} (hne : signClassifier h x ≠ b) :
    labelSign b * h x ≤ 0 := by
  cases b
  · rw [labelSign_false, neg_one_mul, neg_nonpos]
    exact (signClassifier_eq_true_iff.1 (by simpa using hne)).le
  · rw [labelSign_true, one_mul]
    exact signClassifier_eq_false_iff.1 (by simpa using hne)

variable [MeasurableSpace X]

/-- The classifier of a measurable score is measurable. -/
theorem _root_.Measurable.signClassifier (hh : Measurable h) :
    Measurable (TauCeti.signClassifier h) := by
  apply measurable_to_bool
  have : TauCeti.signClassifier h ⁻¹' {true} = {x | 0 < h x} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, signClassifier_eq_true_iff, mem_ofPred_eq]
  rw [this]
  exact measurableSet_lt measurable_const hh

/-- The surrogate risk of a real score `h` under the margin loss `Φ`, with the label read as
`Y = labelSign b = ±1`: the lower integral of `ENNReal.ofReal (Φ (-Y h(X)))`, valued in `ℝ≥0∞`.
Negative values of `Φ` count as `0`, so this is `E max(Φ(-Y h(X)), 0)`, which equals
`E Φ(-Y h(X))` when `Φ` is nonnegative (as the hinge loss is). -/
noncomputable def surrogateRisk (P : Measure (X × Bool)) (Φ : ℝ → ℝ) (h : X → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (Φ (-(labelSign z.2 * h z.1))) ∂P

/-- Unfolding the surrogate risk. -/
theorem surrogateRisk_def (P : Measure (X × Bool)) (Φ : ℝ → ℝ) (h : X → ℝ) :
    surrogateRisk P Φ h = ∫⁻ z, ENNReal.ofReal (Φ (-(labelSign z.2 * h z.1))) ∂P :=
  (rfl)

/-- **Misclassification risk is at most surrogate risk.** For every measure `P` on `X × Bool`,
every measurable margin loss `Φ` with `Φ u ≥ 1` for `u ≥ 0`, and every measurable score `h`, the
misclassification risk of `signClassifier h` is at most the surrogate risk of `h`: a wrong sign
means a margin `labelSign y * h x ≤ 0`, of loss at least `1`. -/
theorem ofReal_classificationError_signClassifier_le_surrogateRisk (P : Measure (X × Bool))
    {Φ : ℝ → ℝ} (hΦ : Measurable Φ) (hΦ1 : ∀ u, 0 ≤ u → 1 ≤ Φ u) (hh : Measurable h) :
    ENNReal.ofReal (classificationError P (signClassifier h)) ≤ surrogateRisk P Φ h := by
  have hf : Measurable fun z : X × Bool ↦ ENNReal.ofReal (Φ (-(labelSign z.2 * h z.1))) :=
    (hΦ.comp ((measurable_labelSign.comp measurable_snd).mul
      (hh.comp measurable_fst)).neg).ennreal_ofReal
  calc ENNReal.ofReal (classificationError P (signClassifier h))
      ≤ P {z | signClassifier h z.1 ≠ z.2} := by
        rw [classificationError_def, measureReal_def]
        exact ENNReal.ofReal_toReal_le
    _ ≤ surrogateRisk P Φ h := by
        rw [surrogateRisk_def]
        exact meas_le_lintegral₀ hf.aemeasurable fun z hz ↦ ENNReal.one_le_ofReal.2
          (hΦ1 _ (neg_nonneg.2 (labelSign_mul_nonpos_of_signClassifier_ne hz)))

/-- **The conditional form of the surrogate risk.** For a finite law `P` with regression
function `η`, a measurable nonnegative loss `Φ` and a measurable score `h`, the surrogate risk is
the integral over the feature marginal of the conditional surrogate risk
`η(x) Φ(-h(x)) + (1 - η(x)) Φ(h(x))`. -/
theorem IsRegressionFunction.surrogateRisk_eq_lintegral {P : Measure (X × Bool)}
    [IsFiniteMeasure P] {η : X → ℝ} (hη : IsRegressionFunction P η) {Φ : ℝ → ℝ}
    (hΦ : Measurable Φ) (hΦ0 : ∀ u, 0 ≤ Φ u) (hh : Measurable h) :
    surrogateRisk P Φ h =
      ∫⁻ x, ENNReal.ofReal (condSurrogateRisk Φ (η x) (h x)) ∂(P.map Prod.fst) := by
  have hf : Measurable fun z : X × Bool ↦ ENNReal.ofReal (Φ (-(labelSign z.2 * h z.1))) :=
    (hΦ.comp ((measurable_labelSign.comp measurable_snd).mul
      (hh.comp measurable_fst)).neg).ennreal_ofReal
  rw [surrogateRisk_def, hη.lintegral_eq hf]
  refine lintegral_congr fun x ↦ ?_
  have h0 := (hη.mem_Icc x).1
  have h1 := sub_nonneg.2 (hη.mem_Icc x).2
  rw [condSurrogateRisk_def, ENNReal.ofReal_add (mul_nonneg h0 (hΦ0 _)) (mul_nonneg h1 (hΦ0 _)),
    ENNReal.ofReal_mul h0, ENNReal.ofReal_mul h1, labelSign_true, labelSign_false, one_mul,
    neg_one_mul, neg_neg]

end TauCeti
