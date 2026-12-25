/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Statistics.Learning.Risk.RegressionFunction

/-!
# Bayes classifier risk

The plug-in rule `bayesClassifier` thresholds a real-valued score at one half, and
`bayesClassifier_preimage_true` identifies its positive prediction set.
For an `IsRegressionFunction`, `classificationError_bayesClassifier` computes the
risk of this rule via the conditional error integral. The excess-risk identity
`classificationError_sub_bayesClassifier` weights disagreement with the rule by the
conditional label margin, giving the comparison `classificationError_bayesClassifier_le` and the
absolute score error bound `classificationError_bayesClassifier_sub_bayesClassifier_le`.

For a logistic posterior `σ (s x)` the rule predicts `true` exactly where the score `s x` is
nonnegative (`bayesClassifier_sigmoid`), so this sign rule is optimal whenever `σ ∘ s` is a
regression function (`classificationError_decide_le_of_isRegressionFunction_sigmoid`).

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
/-- The Boolean value of `bayesClassifier` decides the half-threshold comparison.
Intentionally not a simp lemma: the threshold iff lemmas are the `@[simp]` normal form. -/
theorem bayesClassifier_apply (η : X → ℝ) (x : X) :
    bayesClassifier η x = decide (1 / 2 ≤ η x) := by rw [bayesClassifier]

variable {η : X → ℝ} {x : X}

/-- The Bayes classifier predicts `true` exactly at or above the half threshold. -/
@[simp]
theorem bayesClassifier_eq_true_iff : bayesClassifier η x = true ↔ 1 / 2 ≤ η x := by
  rw [bayesClassifier_apply, decide_eq_true_iff]

/-- The Bayes classifier predicts `false` exactly below the half threshold. -/
@[simp]
theorem bayesClassifier_eq_false_iff : bayesClassifier η x = false ↔ η x < 1 / 2 := by
  rw [← Bool.eq_false_eq_not_eq_true, bayesClassifier_eq_true_iff, not_le]

/-- The positive prediction set is the set of features with scores at least one half. -/
theorem bayesClassifier_preimage_true (η : X → ℝ) :
    bayesClassifier η ⁻¹' {true} = {x | 1 / 2 ≤ η x} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    bayesClassifier_eq_true_iff]

/-- The plug-in rule of a logistic posterior `σ (s x)` predicts `true` exactly where the score
`s x` is nonnegative. -/
theorem bayesClassifier_sigmoid (s : X → ℝ) :
    bayesClassifier (fun x ↦ Real.sigmoid (s x)) = fun x ↦ decide (0 ≤ s x) := by
  funext x
  rw [Bool.eq_iff_iff, bayesClassifier_eq_true_iff, decide_eq_true_iff, one_div,
    ← Real.sigmoid_zero, Real.sigmoid_le_iff]

variable [MeasurableSpace X]

/-- The Bayes classifier is measurable if its half-threshold set is measurable. -/
theorem measurable_bayesClassifier (hη : MeasurableSet {x | 1 / 2 ≤ η x}) :
    Measurable (bayesClassifier η) := by
  apply measurable_to_bool
  rwa [bayesClassifier_preimage_true]

/-- Thresholding a measurable score at one half gives a measurable Bayes classifier. -/
theorem _root_.Measurable.bayesClassifier (hη : Measurable η) : Measurable (bayesClassifier η) :=
  measurable_bayesClassifier (measurableSet_le measurable_const hη)

variable {P : Measure (X × Bool)} [IsFiniteMeasure P]

/-- At a regression function the Bayes rule attains the integral of the pointwise minimum
conditional error (Devroye–Györfi–Lugosi, Theorem 2.1). -/
theorem classificationError_bayesClassifier (hη : IsRegressionFunction P η) :
    classificationError P (bayesClassifier η) =
      ∫ x, min (η x) (1 - η x) ∂(P.map Prod.fst) := by
  rw [hη.classificationError_eq_integral hη.measurable.bayesClassifier]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  cases hx : bayesClassifier η x
  · have hlt : η x < 1 / 2 := bayesClassifier_eq_false_iff.mp hx
    have hmin : η x ≤ 1 - η x := by linarith
    simp only [hx, Bool.false_eq_true, ite_false, min_eq_left hmin]
  · have hle : 1 / 2 ≤ η x := bayesClassifier_eq_true_iff.mp hx
    have hmin : 1 - η x ≤ η x := by linarith
    simp only [hx, ite_true, min_eq_right hmin]

/-- The excess error of a measurable classifier over the Bayes rule is the integral of the
conditional label margin over their disagreement set (Devroye–Györfi–Lugosi, Theorem 2.2). -/
theorem classificationError_sub_bayesClassifier (hη : IsRegressionFunction P η)
    {g : X → Bool} (hg : Measurable g) :
    classificationError P g - classificationError P (bayesClassifier η) =
      ∫ x, (if g x ≠ bayesClassifier η x then |2 * η x - 1| else 0) ∂(P.map Prod.fst) := by
  have hb : Measurable (bayesClassifier η) := hη.measurable.bayesClassifier
  rw [hη.classificationError_eq_integral hg, hη.classificationError_eq_integral hb,
    ← integral_sub (hη.integrable_ite_one_sub hg.aemeasurable)
      (hη.integrable_ite_one_sub hb.aemeasurable)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  cases hx : bayesClassifier η x
  · have hlt : η x < 1 / 2 := bayesClassifier_eq_false_iff.mp hx
    have hmargin : 2 * η x - 1 ≤ 0 := by linarith
    cases hgx : g x
    · simp [hgx, hx]
    · simp only [hgx, hx, Bool.false_eq_true, ite_true, ite_false,
        ite_eq_left (Ne.symm Bool.false_ne_true), abs_of_nonpos hmargin]
      ring
  · have hle : 1 / 2 ≤ η x := bayesClassifier_eq_true_iff.mp hx
    have hmargin : 0 ≤ 2 * η x - 1 := by linarith
    cases hgx : g x
    · simp only [hgx, hx, Bool.false_eq_true, ite_true, ite_false,
        ite_eq_left Bool.false_ne_true, abs_of_nonneg hmargin]
      ring
    · simp [hgx, hx]

open Classical in
/-- The Bayes rule of a regression function has error at most that of any classifier,
with no measurability requirement on the competitor (Devroye–Györfi–Lugosi, Theorem 2.1). -/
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
      have hnot : x ∉ A := by simpa only [A, Set.mem_preimage] using hx
      exact hz (by simp only [h, ite_eq_right hnot])
    · apply subset_toMeasurable P E
      intro hg
      have hmem : (x, false) ∈ E := by simp [E, hg]
      have hx : x ∈ A := by simpa only [A, Set.mem_preimage] using subset_toMeasurable P E hmem
      exact hz (by simp only [h, ite_eq_left hx])
  calc
    classificationError P (bayesClassifier η) ≤ classificationError P h := by
      rw [← sub_nonneg, classificationError_sub_bayesClassifier hη hh]
      exact integral_nonneg fun x ↦ by split <;> positivity
    _ ≤ P.real (toMeasurable P E) := by
      rw [classificationError_def]
      exact measureReal_mono hsub
    _ = classificationError P g := by
      simp only [classificationError_def, measureReal_def, measure_toMeasurable, E]

/-- **The Bayes rule of a logistic posterior.** If `σ (s x)` is a posterior probability of
`true`, then predicting `true` exactly where `0 ≤ s x` has classification error at most that of
any classifier. -/
theorem classificationError_decide_le_of_isRegressionFunction_sigmoid {s : X → ℝ}
    (hs : IsRegressionFunction P fun x ↦ Real.sigmoid (s x)) (g : X → Bool) :
    classificationError P (fun x ↦ decide (0 ≤ s x)) ≤ classificationError P g := by
  simpa only [bayesClassifier_sigmoid] using classificationError_bayesClassifier_le hs g

/-- The excess `classificationError` of the plug-in rule `bayesClassifier ηhat` is at most twice
its integrated absolute score error. Only the half-threshold set of `ηhat` needs to be measurable,
and its absolute error relative to the regression function `η` must be integrable under the feature
marginal (Devroye–Györfi–Lugosi, Theorem 2.2). -/
theorem classificationError_bayesClassifier_sub_bayesClassifier_le
    (hη : IsRegressionFunction P η) {ηhat : X → ℝ}
    (hthreshold : MeasurableSet {x | 1 / 2 ≤ ηhat x})
    (herr : Integrable (fun x ↦ |ηhat x - η x|) (P.map Prod.fst)) :
    classificationError P (bayesClassifier ηhat) - classificationError P (bayesClassifier η) ≤
      2 * ∫ x, |ηhat x - η x| ∂(P.map Prod.fst) := by
  have hh : Measurable (bayesClassifier ηhat) := measurable_bayesClassifier hthreshold
  rw [classificationError_sub_bayesClassifier hη hh, ← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (herr.const_mul 2) (ae_of_all _ fun x ↦ ?_)
  · exact ae_of_all _ fun x ↦ by
      dsimp only [Pi.zero_apply]
      split <;> positivity
  · dsimp only
    split_ifs with hne
    · rw [abs_le]
      have hlo : -|ηhat x - η x| ≤ ηhat x - η x := neg_abs_le _
      have hhi : ηhat x - η x ≤ |ηhat x - η x| := le_abs_self _
      cases hηx : bayesClassifier η x
      · have hhatle : 1 / 2 ≤ ηhat x := bayesClassifier_eq_true_iff.mp
          (Bool.eq_true_of_not_eq_false (by simpa only [hηx] using hne))
        have hηlt : η x < 1 / 2 := bayesClassifier_eq_false_iff.mp hηx
        constructor <;> linarith
      · have hhatlt : ηhat x < 1 / 2 := bayesClassifier_eq_false_iff.mp
          (Bool.eq_false_of_not_eq_true (by simpa only [hηx] using hne))
        have hηle : 1 / 2 ≤ η x := bayesClassifier_eq_true_iff.mp hηx
        constructor <;> linarith
    · positivity

end TauCeti
