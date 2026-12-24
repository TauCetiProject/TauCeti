/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Learning.Risk.BayesClassifier
public import TauCeti.Statistics.Learning.Risk.Surrogate
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# The hinge loss and the sign classifier

The hinge loss `hingeLoss u = max(0, 1 + u)` is the margin surrogate of the support vector
machine: at `u = -(y h(x))` it is `max(0, 1 - y h(x))`. Its conditional risk is
`C(η, u) = η max(0, 1 - u) + (1 - η) max(0, 1 + u)`.

For a finite law `P` on `X × Bool` with regression function `η` and Bayes risk
`R* = classificationError P (bayesClassifier η)`, this file computes the least hinge risk of a
measurable score, `2R*`, attained at the score `labelSign ∘ bayesClassifier η`, and proves that
the excess misclassification risk of the sign classifier of a measurable score is at most its
excess hinge risk. No hypothesis is made on the set where the score vanishes: `signClassifier`
predicts `false` there, and the comparison holds for this tie-breaking rule.

The proof is pointwise. For `η ∈ [0, 1]`, `C(η, u) ≥ 2 min(η, 1 - η)` with equality at
`u = labelSign (decide (1/2 ≤ η))`, and a score of the wrong sign has `C(η, u) ≥ C(η, 0) = 1`,
which is `|2η - 1| + 2 min(η, 1 - η)`. Integrating against the feature marginal, through the
conditional form of the surrogate risk and the excess-risk identity of the Bayes classifier,
gives the results.

## Main definitions

* `TauCeti.hingeLoss u = max(0, 1 + u)`.

## Main results

* `TauCeti.convexOn_hingeLoss`, `TauCeti.lipschitzWith_one_hingeLoss`: the hinge loss is convex
  and `1`-Lipschitz.
* `TauCeti.ofReal_classificationError_signClassifier_le_surrogateRisk_hingeLoss`: for every
  measurable score `h`, the misclassification risk of `signClassifier h` is at most the hinge risk
  of `h`.
* `TauCeti.two_mul_min_le_condSurrogateRisk_hingeLoss`,
  `TauCeti.condSurrogateRisk_hingeLoss_labelSign_bayesClassifier`,
  `TauCeti.one_le_condSurrogateRisk_hingeLoss`: the pointwise facts above.
* `TauCeti.ofReal_two_mul_classificationError_bayesClassifier_le_surrogateRisk_hingeLoss`: every
  measurable score has hinge risk at least `2R*`.
* `TauCeti.surrogateRisk_hingeLoss_labelSign_bayesClassifier`: the score
  `labelSign ∘ bayesClassifier η` has hinge risk `2R*`.
* `TauCeti.iInf_surrogateRisk_hingeLoss`: the least hinge risk of a measurable score is `2R*`.
* `TauCeti.ofReal_classificationError_signClassifier_sub_le`: for every measurable score `h`,
  `classificationError P (signClassifier h) - R* ≤ surrogateRisk P hingeLoss h - 2R*`.

## References

* P. L. Bartlett, M. I. Jordan and J. D. McAuliffe, *Convexity, classification, and risk bounds*,
  J. Amer. Statist. Assoc. 101 (2006), 138–156; in the preprint numbering, Theorem 3(1), p. 12,
  with the hinge loss of Example 4, pp. 19–20 (`H(η) = 2 min(η, 1 - η)`, `ψ(θ) = |θ|`), and the
  convention `sign(0) = -1`, p. 7.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- The hinge loss `max(0, 1 + u)`, in the orientation of a margin surrogate: at `u = -(y h(x))`
it is the hinge loss `max(0, 1 - y h(x))` of the margin `y h(x)`. -/
noncomputable def hingeLoss (u : ℝ) : ℝ := max 0 (1 + u)

/-- Unfolding the hinge loss. -/
theorem hingeLoss_def (u : ℝ) : hingeLoss u = max 0 (1 + u) :=
  (rfl)

/-- The hinge loss is nonnegative. -/
theorem hingeLoss_nonneg (u : ℝ) : 0 ≤ hingeLoss u :=
  le_max_left _ _

/-- The hinge loss is continuous. -/
@[fun_prop]
theorem continuous_hingeLoss : Continuous hingeLoss :=
  continuous_const.max (continuous_const.add continuous_id)

/-- The hinge loss is convex. -/
theorem convexOn_hingeLoss : ConvexOn ℝ univ hingeLoss :=
  (convexOn_const 0 convex_univ).sup ((convexOn_const 1 convex_univ).add (convexOn_id convex_univ))

/-- The hinge loss is `1`-Lipschitz. -/
theorem lipschitzWith_one_hingeLoss : LipschitzWith 1 hingeLoss :=
  (LipschitzWith.of_dist_le_mul fun u v ↦ by simp [Real.dist_eq]).const_max 0

/-- The conditional hinge risk `η max(0, 1 - u) + (1 - η) max(0, 1 + u)`. -/
theorem condSurrogateRisk_hingeLoss (η u : ℝ) :
    condSurrogateRisk hingeLoss η u = η * max 0 (1 - u) + (1 - η) * max 0 (1 + u) := by
  rw [condSurrogateRisk_def, hingeLoss_def, hingeLoss_def, ← sub_eq_add_neg]

/-- For `η ∈ [0, 1]`, the conditional hinge risk is at least `2 min(η, 1 - η)`. -/
theorem two_mul_min_le_condSurrogateRisk_hingeLoss {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    2 * min η (1 - η) ≤ condSurrogateRisk hingeLoss η u := by
  obtain ⟨h0, h1⟩ := hη
  rw [condSurrogateRisk_hingeLoss]
  have hm := min_le_left η (1 - η)
  have hm' := min_le_right η (1 - η)
  rcases le_total u (-1) with hu | hu
  · rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - u), max_eq_left (by linarith : 1 + u ≤ 0)]
    nlinarith
  rcases le_total u 1 with hu' | hu'
  · rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - u), max_eq_right (by linarith : (0 : ℝ) ≤ 1 + u)]
    rcases le_total η (1 - η) with hη' | hη'
    · rw [min_eq_left hη']
      nlinarith
    · rw [min_eq_right hη']
      nlinarith
  · rw [max_eq_left (by linarith : 1 - u ≤ 0), max_eq_right (by linarith : (0 : ℝ) ≤ 1 + u)]
    nlinarith

/-- The conditional hinge risk at the score `labelSign (bayesClassifier η x)` is
`2 min(η(x), 1 - η(x))`. -/
theorem condSurrogateRisk_hingeLoss_labelSign_bayesClassifier {X : Type*} (η : X → ℝ) (x : X) :
    condSurrogateRisk hingeLoss (η x) (labelSign (bayesClassifier η x)) =
      2 * min (η x) (1 - η x) := by
  rw [condSurrogateRisk_hingeLoss]
  cases hb : bayesClassifier η x
  · have hlt : η x < 1 / 2 := bayesClassifier_eq_false_iff.mp hb
    rw [labelSign_false, min_eq_left (by linarith)]
    norm_num
    ring
  · have hle : 1 / 2 ≤ η x := bayesClassifier_eq_true_iff.mp hb
    rw [labelSign_true, min_eq_right (by linarith)]
    norm_num
    ring

/-- A score `u` of the wrong sign, in the sense `(1 - 2η) u ≥ 0` (so `u ≥ 0` where `η < 1/2` and
`u ≤ 0` where `η > 1/2`), has conditional hinge risk at least `1`, the conditional hinge risk of
the score `0`. -/
theorem one_le_condSurrogateRisk_hingeLoss {η u : ℝ} (hu : 0 ≤ (1 - 2 * η) * u) :
    1 ≤ condSurrogateRisk hingeLoss η u := by
  rw [condSurrogateRisk_hingeLoss]
  rcases le_total u (-1) with hu1 | hu1
  · have hη : 1 / 2 ≤ η := by nlinarith
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - u), max_eq_left (by linarith : 1 + u ≤ 0)]
    nlinarith
  rcases le_total u 1 with hu2 | hu2
  · rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - u), max_eq_right (by linarith : (0 : ℝ) ≤ 1 + u)]
    nlinarith
  · have hη : η ≤ 1 / 2 := by nlinarith
    rw [max_eq_left (by linarith : 1 - u ≤ 0), max_eq_right (by linarith : (0 : ℝ) ≤ 1 + u)]
    nlinarith

/-- Where the classifier of a score `h` predicts the wrong label `b`, the hinge loss
`hingeLoss (-(labelSign b * h x)) = max(0, 1 - labelSign b * h x)` is at least `1`. -/
theorem one_le_hingeLoss_of_signClassifier_ne {X : Type*} {h : X → ℝ} {x : X} {b : Bool}
    (hne : signClassifier h x ≠ b) : 1 ≤ hingeLoss (-(labelSign b * h x)) := by
  rw [hingeLoss_def]
  refine le_max_of_le_right ?_
  cases b
  · have : 0 < h x := signClassifier_eq_true_iff.1 (by simpa using hne)
    rw [labelSign_false]
    linarith
  · have : h x ≤ 0 := signClassifier_eq_false_iff.1 (by simpa using hne)
    rw [labelSign_true]
    linarith

/-- **Misclassification risk is at most hinge risk.** For every measure `P` on `X × Bool` and
every measurable score `h`, the misclassification risk of `signClassifier h` is at most the hinge
risk of `h`: a wrong sign means a margin `labelSign y * h x ≤ 0`, of hinge loss at least `1`. -/
theorem ofReal_classificationError_signClassifier_le_surrogateRisk_hingeLoss {X : Type*}
    [MeasurableSpace X] (P : Measure (X × Bool)) {h : X → ℝ} (hh : Measurable h) :
    ENNReal.ofReal (classificationError P (signClassifier h)) ≤ surrogateRisk P hingeLoss h := by
  have hf : Measurable fun z : X × Bool ↦ ENNReal.ofReal (hingeLoss (-(labelSign z.2 * h z.1))) :=
    (continuous_hingeLoss.measurable.comp ((measurable_labelSign.comp measurable_snd).mul
      (hh.comp measurable_fst)).neg).ennreal_ofReal
  calc ENNReal.ofReal (classificationError P (signClassifier h))
      ≤ P {z | signClassifier h z.1 ≠ z.2} := by
        rw [classificationError_def, measureReal_def]
        exact ENNReal.ofReal_toReal_le
    _ ≤ P {z | 1 ≤ ENNReal.ofReal (hingeLoss (-(labelSign z.2 * h z.1)))} := by
        refine measure_mono fun z hz ↦ ?_
        rw [mem_ofPred_eq, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_hingeLoss_of_signClassifier_ne hz)
    _ = 1 * P {z | 1 ≤ ENNReal.ofReal (hingeLoss (-(labelSign z.2 * h z.1)))} := (one_mul _).symm
    _ ≤ surrogateRisk P hingeLoss h := by
        rw [surrogateRisk_def]
        exact mul_meas_ge_le_lintegral₀ hf.aemeasurable 1

/-- Pointwise, the integrand of the excess misclassification risk of `signClassifier h` plus
`2 min(η, 1 - η)` is at most the conditional hinge risk of `h`. -/
private theorem ite_ne_add_two_mul_min_le {X : Type*} {η : X → ℝ} (h : X → ℝ) {x : X}
    (hη : η x ∈ Icc (0 : ℝ) 1) :
    (if signClassifier h x ≠ bayesClassifier η x then |2 * η x - 1| else 0) +
        2 * min (η x) (1 - η x) ≤ condSurrogateRisk hingeLoss (η x) (h x) := by
  split_ifs with hne
  · have hu : 0 ≤ (1 - 2 * η x) * h x := by
      rcases lt_or_ge 0 (h x) with hpos | hle
      · have hlt : η x < 1 / 2 := not_le.1 fun hge ↦ hne <| by
          rw [signClassifier_eq_true_iff.2 hpos, bayesClassifier_eq_true_iff.2 hge]
        exact mul_nonneg (by linarith) hpos.le
      · have hge : 1 / 2 ≤ η x := not_lt.1 fun hlt ↦ hne <| by
          rw [signClassifier_eq_false_iff.2 hle, bayesClassifier_eq_false_iff.2 hlt]
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hle
    -- At a wrong sign, `|2η - 1| + 2 min(η, 1 - η) = 1`.
    refine le_trans (le_of_eq ?_) (one_le_condSurrogateRisk_hingeLoss hu)
    have hmin : 2 * min (η x) (1 - η x) = η x + (1 - η x) - |1 - η x - η x| := by
      rw [two_mul, ← two_nsmul]
      exact two_nsmul_inf_eq_add_sub_abs_sub _ _
    rw [hmin, abs_sub_comm, show 1 - η x - η x = 1 - 2 * η x by ring]
    ring
  · rw [zero_add]
    exact two_mul_min_le_condSurrogateRisk_hingeLoss hη (h x)

variable {X : Type*} [MeasurableSpace X] {P : Measure (X × Bool)} [IsFiniteMeasure P]
  {η : X → ℝ}

/-- The integral of `2 min(η, 1 - η)` against the feature marginal is twice the Bayes risk. -/
private theorem lintegral_two_mul_min (hη : IsRegressionFunction P η) :
    ∫⁻ x, ENNReal.ofReal (2 * min (η x) (1 - η x)) ∂(P.map Prod.fst) =
      ENNReal.ofReal (2 * classificationError P (bayesClassifier η)) := by
  have hmin : ∀ x, 0 ≤ min (η x) (1 - η x) := fun x ↦
    le_min (hη.mem_Icc x).1 (sub_nonneg.2 (hη.mem_Icc x).2)
  have hint : Integrable (fun x ↦ 2 * min (η x) (1 - η x)) (P.map Prod.fst) :=
    (hη.integrable.inf ((integrable_const (1 : ℝ)).sub hη.integrable)).const_mul 2
  rw [classificationError_bayesClassifier hη, ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ mul_nonneg zero_le_two (hmin x))]

/-- The conditional form of the hinge risk of a measurable score. -/
private theorem surrogateRisk_hingeLoss_eq (hη : IsRegressionFunction P η) {h : X → ℝ}
    (hh : Measurable h) :
    surrogateRisk P hingeLoss h =
      ∫⁻ x, ENNReal.ofReal (condSurrogateRisk hingeLoss (η x) (h x)) ∂(P.map Prod.fst) :=
  hη.surrogateRisk_eq_lintegral continuous_hingeLoss.measurable hingeLoss_nonneg hh

/-- **The hinge risk is at least twice the Bayes risk**: for a finite law with regression
function `η`, every measurable score has hinge risk at least
`2 classificationError P (bayesClassifier η)`. -/
theorem ofReal_two_mul_classificationError_bayesClassifier_le_surrogateRisk_hingeLoss
    (hη : IsRegressionFunction P η) {g : X → ℝ} (hg : Measurable g) :
    ENNReal.ofReal (2 * classificationError P (bayesClassifier η)) ≤
      surrogateRisk P hingeLoss g := by
  rw [← lintegral_two_mul_min hη, surrogateRisk_hingeLoss_eq hη hg]
  exact lintegral_mono fun x ↦
    ENNReal.ofReal_le_ofReal (two_mul_min_le_condSurrogateRisk_hingeLoss (hη.mem_Icc x) (g x))

/-- **The Bayes score attains the least hinge risk**: for a finite law with regression function
`η`, the score `labelSign ∘ bayesClassifier η` has hinge risk
`2 classificationError P (bayesClassifier η)`. -/
theorem surrogateRisk_hingeLoss_labelSign_bayesClassifier (hη : IsRegressionFunction P η) :
    surrogateRisk P hingeLoss (fun x ↦ labelSign (bayesClassifier η x)) =
      ENNReal.ofReal (2 * classificationError P (bayesClassifier η)) := by
  rw [surrogateRisk_hingeLoss_eq (h := fun x ↦ labelSign (bayesClassifier η x)) hη
      (measurable_labelSign.comp hη.measurable.bayesClassifier),
    ← lintegral_two_mul_min hη]
  simp only [condSurrogateRisk_hingeLoss_labelSign_bayesClassifier]

/-- **The least hinge risk**: for a finite law with regression function `η`, the infimum of the
hinge risk over measurable scores is `2 classificationError P (bayesClassifier η)`. -/
theorem iInf_surrogateRisk_hingeLoss (hη : IsRegressionFunction P η) :
    ⨅ (g : X → ℝ) (_ : Measurable g), surrogateRisk P hingeLoss g =
      ENNReal.ofReal (2 * classificationError P (bayesClassifier η)) :=
  le_antisymm
    ((iInf₂_le _ (measurable_labelSign.comp hη.measurable.bayesClassifier)).trans_eq
      (surrogateRisk_hingeLoss_labelSign_bayesClassifier hη))
    (le_iInf₂ fun _ hg ↦
      ofReal_two_mul_classificationError_bayesClassifier_le_surrogateRisk_hingeLoss hη hg)

/-- **Excess misclassification risk is at most excess hinge risk.** For a finite law with
regression function `η` and Bayes risk `R* = classificationError P (bayesClassifier η)`, every
measurable score `h` satisfies
`classificationError P (signClassifier h) - R* ≤ surrogateRisk P hingeLoss h - 2R*`, with no
hypothesis on the set where `h` vanishes. -/
theorem ofReal_classificationError_signClassifier_sub_le (hη : IsRegressionFunction P η)
    {h : X → ℝ} (hh : Measurable h) :
    ENNReal.ofReal (classificationError P (signClassifier h) -
        classificationError P (bayesClassifier η)) ≤
      surrogateRisk P hingeLoss h -
        ENNReal.ofReal (2 * classificationError P (bayesClassifier η)) := by
  set F : X → ℝ := fun x ↦
    if signClassifier h x ≠ bayesClassifier η x then |2 * η x - 1| else 0 with hF
  have hF0 : ∀ x, 0 ≤ F x := fun x ↦ by
    simp only [hF]
    split <;> positivity
  have hmin : ∀ x, 0 ≤ 2 * min (η x) (1 - η x) := fun x ↦
    mul_nonneg zero_le_two (le_min (hη.mem_Icc x).1 (sub_nonneg.2 (hη.mem_Icc x).2))
  -- The excess misclassification risk is the integral of `F`, and the hinge risk is the
  -- integral of the conditional hinge risk, which dominates `F + 2 min(η, 1 - η)`.
  refine ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top ?_
  rw [classificationError_sub_bayesClassifier hη hh.signClassifier, ← hF,
    ← lintegral_two_mul_min hη, surrogateRisk_hingeLoss_eq hη hh]
  refine (add_le_add MeasureTheory.ofReal_integral_le_lintegral_ofReal le_rfl).trans <|
    (le_lintegral_add _ _).trans <| lintegral_mono fun x ↦ ?_
  rw [← ENNReal.ofReal_add (hF0 x) (hmin x)]
  exact ENNReal.ofReal_le_ofReal (ite_ne_add_two_mul_min_le h (hη.mem_Icc x))

end TauCeti
