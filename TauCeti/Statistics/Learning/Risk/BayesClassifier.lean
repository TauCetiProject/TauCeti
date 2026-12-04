/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Statistics.Learning.Risk.RegressionFunction

/-!
# Bayes classifier risk

The plug-in rule `bayesClassifier` thresholds a real-valued score at one half.
For an `IsRegressionFunction`, `classificationError_bayesClassifier` computes the
risk of this rule via the conditional error integral. The excess-risk identity
`classificationError_sub_bayesClassifier` weights disagreement with the rule by the
conditional label margin, giving the comparison `classificationError_bayesClassifier_le`.

## References

* L. Devroye, L. Györfi, G. Lugosi, *A Probabilistic Theory of Pattern Recognition*
  (1996), Theorems 2.1 and 2.2.
-/

public section

open MeasureTheory

namespace TauCeti

variable {X : Type*}

open Classical in
/-- Predict `true` when the score is at least one half, including at ties. -/
noncomputable def bayesClassifier (η : X → ℝ) (x : X) : Bool :=
  decide (1 / 2 ≤ η x)

open Classical in
/-- The Boolean value of `bayesClassifier` decides the score threshold comparison. -/
@[simp]
theorem bayesClassifier_apply (η : X → ℝ) (x : X) : bayesClassifier η x = decide (1 / 2 ≤ η x) := by
  rw [bayesClassifier]

variable [MeasurableSpace X] {η : X → ℝ}

/-- The plug-in Bayes classifier of a measurable score is measurable. -/
theorem measurable_bayesClassifier (hη : Measurable η) : Measurable (bayesClassifier η) := by
  classical
  have hs : MeasurableSet {x | 1 / 2 ≤ η x} := measurableSet_le measurable_const hη
  have hm : Measurable (fun x ↦ bayesClassifier η x) := by
    simpa using (measurable_const.ite hs measurable_const :
      Measurable fun x ↦ if 1 / 2 ≤ η x then true else false)
  exact hm

variable {P : Measure (X × Bool)} [IsFiniteMeasure P]

/-- At a regression function the Bayes rule attains the integral of the pointwise minimum
conditional error (Devroye–Györfi–Lugosi, Theorem 2.1). -/
theorem classificationError_bayesClassifier (hη : IsRegressionFunction P η) :
    classificationError P (bayesClassifier η) =
      ∫ x, min (η x) (1 - η x) ∂(P.map Prod.fst) := by
  rw [hη.classificationError_eq_integral (measurable_bayesClassifier hη.measurable)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : 1 / 2 ≤ η x
  · have hmin : 1 - η x ≤ η x := by linarith
    simp only [bayesClassifier_apply, decide_eq_true hx, ite_true, min_eq_right hmin]
  · have hmin : η x ≤ 1 - η x := by linarith
    simp only [bayesClassifier_apply, decide_eq_false hx, Bool.false_eq_true, ite_false,
      min_eq_left hmin]

/-- The excess error of a measurable classifier over the Bayes rule is the integral of the
conditional label margin over their disagreement set (Devroye–Györfi–Lugosi, Theorem 2.2). -/
theorem classificationError_sub_bayesClassifier (hη : IsRegressionFunction P η)
    {g : X → Bool} (hg : Measurable g) :
    classificationError P g - classificationError P (bayesClassifier η) =
      ∫ x, (if g x ≠ bayesClassifier η x then |2 * η x - 1| else 0) ∂(P.map Prod.fst) := by
  have hb : Measurable (bayesClassifier η) := measurable_bayesClassifier hη.measurable
  have hInt {h : X → Bool} (hh : Measurable h) :
      Integrable (fun x ↦ if h x then 1 - η x else η x) (P.map Prod.fst) := by
    classical
    have hs : MeasurableSet (h ⁻¹' {true}) := hh (measurableSet_singleton true)
    have hc : Integrable (fun x ↦ 1 - η x) (P.map Prod.fst) :=
      (integrable_const 1).sub' hη.integrable
    refine (Integrable.piecewise hs.nullMeasurableSet hc.integrableOn
      hη.integrable.integrableOn).congr (ae_of_all _ fun x ↦ ?_)
    simp [Set.piecewise]
  rw [hη.classificationError_eq_integral hg, hη.classificationError_eq_integral hb,
    ← integral_sub (hInt hg) (hInt hb)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : 1 / 2 ≤ η x
  · have hmargin : 0 ≤ 2 * η x - 1 := by linarith
    have hb' : bayesClassifier η x = true := (bayesClassifier_apply η x).trans (decide_eq_true hx)
    simp only [hb']
    cases g x <;> simp [abs_of_nonneg hmargin]; ring
  · have hmargin : 2 * η x - 1 ≤ 0 := by linarith
    have hb' : bayesClassifier η x = false := (bayesClassifier_apply η x).trans (decide_eq_false hx)
    simp only [hb']
    cases g x <;> simp [abs_of_nonpos hmargin]; ring

open Classical in
/-- The Bayes rule of a regression function minimizes classification error. Even for a
nonmeasurable competitor, its error mass bounds the error of a measurable classifier obtained
from a measurable hull of its error set (cf. Devroye–Györfi–Lugosi, Theorem 2.1). -/
theorem classificationError_bayesClassifier_le (hη : IsRegressionFunction P η) (g : X → Bool) :
    classificationError P (bayesClassifier η) ≤ classificationError P g := by
  let E : Set (X × Bool) := {z | g z.1 ≠ z.2}
  -- Predict true precisely where the hull allows a mistake on the label false.
  let A : Set X := (fun x ↦ (x, false)) ⁻¹' toMeasurable P E
  let h : X → Bool := fun x ↦ if x ∈ A then true else false
  have hA : MeasurableSet A :=
    (measurable_id.prodMk measurable_const) (measurableSet_toMeasurable P E)
  have hh : Measurable h := measurable_const.ite hA measurable_const
  have hsub : {z | h z.1 ≠ z.2} ⊆ toMeasurable P E := by
    rintro ⟨x, b⟩ hz
    cases b
    · by_contra hx
      have hnot : x ∉ A := hx
      exact hz (ite_eq_right hnot)
    · apply subset_toMeasurable P E
      intro hg
      have hmem : (x, false) ∈ E := by simp [E, hg]
      have hx : x ∈ A := subset_toMeasurable P E hmem
      exact hz (ite_eq_left hx)
  calc
    classificationError P (bayesClassifier η) ≤ classificationError P h := by
      rw [← sub_nonneg, classificationError_sub_bayesClassifier hη hh]
      exact integral_nonneg fun x ↦ by split <;> positivity
    _ ≤ P.real (toMeasurable P E) := by
      rw [classificationError_def]
      exact measureReal_mono hsub
    _ = classificationError P g := by
      simp only [classificationError_def, measureReal_def, measure_toMeasurable, E]

end TauCeti
