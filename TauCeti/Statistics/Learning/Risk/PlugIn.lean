/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Learning.Risk.BayesClassifier
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Plug-in classification under a margin condition

If the estimated score is within `δ` of the regression function, the two threshold rules
can disagree only within distance `δ` of the decision boundary. Bounding the mass of that
band at this single scale gives the fast rate for the excess classification error.
-/

public section

open MeasureTheory

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {P : Measure (X × Bool)} [IsFiniteMeasure P]
  {η ηhat : X → ℝ} {C α δ : ℝ}

/-- A margin bound at the scale of the score error gives the plug-in excess risk bound
`2 C δ^(α+1)`. Only the threshold set of the estimate must be measurable, and the uniform
error bound need only hold almost everywhere under the feature marginal. -/
theorem classificationError_bayesClassifier_sub_le_of_margin (hη : IsRegressionFunction P η)
    (hthreshold : MeasurableSet {x | 1 / 2 ≤ ηhat x}) (hδ : 0 < δ)
    (hmargin : (P.map Prod.fst).real {x | |η x - 1 / 2| ≤ δ} ≤ C * δ ^ α)
    (herr : ∀ᵐ x ∂(P.map Prod.fst), |ηhat x - η x| ≤ δ) :
    classificationError P (bayesClassifier ηhat) - classificationError P (bayesClassifier η) ≤
      2 * C * δ ^ (α + 1) := by
  let A := {x | |η x - 1 / 2| ≤ δ}
  have hA : MeasurableSet A :=
    measurableSet_le (continuous_abs.measurable.comp
      (hη.measurable.sub measurable_const)) measurable_const
  rw [classificationError_sub_bayesClassifier hη (measurable_bayesClassifier hthreshold)]
  calc
    _ ≤ ∫ x, A.indicator (fun _ ↦ 2 * δ) x ∂(P.map Prod.fst) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ ?_)
        ((integrable_const _).indicator hA) ?_
      · simp only [Pi.zero_apply]
        split <;> positivity
      filter_upwards [herr] with x hx
      rw [Set.indicator_apply]
      by_cases h : x ∈ A
      · rw [ite_eq_left h]
        change |η x - 1 / 2| ≤ δ at h
        split
        · rw [show 2 * η x - 1 = 2 * (η x - 1 / 2) by ring, abs_mul, abs_of_pos zero_lt_two]
          exact mul_le_mul_of_nonneg_left h zero_le_two
        · positivity
      · rw [ite_eq_right h]
        have heq : bayesClassifier ηhat x = bayesClassifier η x := by
          rw [Bool.eq_iff_iff, bayesClassifier_eq_true_iff, bayesClassifier_eq_true_iff]
          change ¬ |η x - 1 / 2| ≤ δ at h
          rw [abs_le] at h hx
          constructor <;> intro ha <;> by_contra hb <;> apply h <;> constructor <;> linarith
        simp [heq]
    _ = (P.map Prod.fst).real A * (2 * δ) := by rw [integral_indicator_const _ hA, smul_eq_mul]
    _ ≤ C * δ ^ α * (2 * δ) := mul_le_mul_of_nonneg_right hmargin (by positivity)
    _ = _ := by rw [Real.rpow_add_one hδ.ne']; ring

end TauCeti
