/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Ramp
public import TauCeti.Statistics.Learning.Risk.Basic
import TauCeti.Algebra.Order.BigOperators.Expect

/-!
# Margin error, the ramp loss and the empirical margin loss

A real score `h : X → ℝ` classifies a labelled point `(x, y) ∈ X × Bool` through its margin
`labelSign y * h x`, which is positive exactly when `h x` has the sign of the label. This file
sets up the losses of the margin bound for real-valued classifiers.

* The margin error `marginError P h = P.real {z | labelSign z.2 * h z.1 ≤ 0}` is the mass of the
  points with a nonpositive margin: ties `h x = 0` count as errors. As for every `Measure.real`,
  an infinite mass is recorded as `0`. Under a finite measure it dominates the error of the sign
  rule `x ↦ decide (0 < h x)`, which does not count a tie with label `false` as an error, and
  the two agree when ties are null.
* The ramp loss `rampLoss ρ u = min 1 (max 0 (1 - u / ρ))` of a margin `u` at a margin parameter
  `ρ > 0` is `1` for `u ≤ 0`, `0` for `u ≥ ρ`, and affine in between. It is squeezed between the
  indicators of `u ≤ 0` and of `u ≤ ρ`, it is `|ρ|⁻¹`-Lipschitz, and it decreases as the margin
  grows and increases with `ρ`.
* The empirical margin loss `empiricalMarginLoss ρ h z` is the average ramp loss of the margins
  of `h` on a sample `z : Fin n → X × Bool`. For `ρ ≥ 0` it is at least the empirical error of the
  sign rule. For `ρ > 0` it is at most the fraction of sample margins at most `ρ`, it vanishes
  exactly when every sample margin is at least `ρ`, and it increases with `ρ`.

`TauCeti.marginError_le_integral_rampLoss` bounds the margin error by the expected ramp loss.
Together with the contraction of the class of ramp losses (in
`TauCeti.Statistics.Learning.Rademacher.Margin`), this is how a uniform deviation bound for the
ramp losses becomes a margin bound for the misclassification risk.

## Main definitions

* `TauCeti.marginError P h`: the mass of the points with nonpositive margin.
* `TauCeti.rampLoss ρ u`: the ramp loss of the margin `u` at margin parameter `ρ`.
* `TauCeti.empiricalMarginLoss ρ h z`: the average ramp loss of the sample margins.

## Main results

* `TauCeti.classificationError_le_marginError`: the sign rule errs at most on the points of
  nonpositive margin.
* `TauCeti.classificationError_eq_marginError`: when ties `h x = 0` are null, the margin error is
  the error of the sign rule.
* `TauCeti.indicator_Iic_le_rampLoss`, `TauCeti.rampLoss_le_indicator_Iic`: the ramp loss lies
  between the indicators of `u ≤ 0` (for `ρ ≥ 0`) and `u ≤ ρ` (for `ρ > 0`).
* `TauCeti.rampLoss_eq_zero_iff`, `TauCeti.rampLoss_eq_one_iff`: for `ρ > 0` the ramp loss
  vanishes exactly at margins `≥ ρ` and is `1` exactly at nonpositive margins.
* `TauCeti.lipschitzWith_rampLoss`, `TauCeti.antitone_rampLoss`,
  `TauCeti.monotoneOn_rampLoss_left`.
* `TauCeti.marginError_le_integral_rampLoss`: the margin error is at most the expected ramp loss.
* `TauCeti.monotoneOn_empiricalMarginLoss_left`: on a fixed sample the empirical margin loss
  increases with the margin parameter `ρ > 0`.
* `TauCeti.empiricalError_le_empiricalMarginLoss`,
  `TauCeti.empiricalMarginLoss_le_card_filter_div`,
  `TauCeti.empiricalMarginLoss_eq_zero_iff`, `TauCeti.empiricalMarginLoss_eq_zero_of_le`,
  `TauCeti.integral_empiricalMarginLoss`.

## References

* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT
  Press, 2018: Def. 5.5 (the margin loss), p. 92, and the proof of Thm. 5.8, pp. 94–95, whose
  step `1{u ≤ 0} ≤ Φ_ρ(u)` is the comparison lemma here.
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

/-! ### The margin error -/

section MarginError

variable {X : Type*} [MeasurableSpace X]

/-- The margin error of a real score `h : X → ℝ` under a measure `P` on `X × Bool`: the
real-valued outer mass `P.real {z | labelSign z.2 * h z.1 ≤ 0}` of the points whose margin is
nonpositive, which is `0` when that mass is infinite. Ties `h x = 0` count as errors whatever the
label. For a probability law `P` and a measurable `h` it is the probability `P(Y h(X) ≤ 0)`. -/
def marginError (P : Measure (X × Bool)) (h : X → ℝ) : ℝ :=
  P.real {z | labelSign z.2 * h z.1 ≤ 0}

/-- The defining formula of `marginError`. -/
theorem marginError_def (P : Measure (X × Bool)) (h : X → ℝ) :
    marginError P h = P.real {z | labelSign z.2 * h z.1 ≤ 0} :=
  (rfl)

/-- The margin error is nonnegative. -/
@[simp]
theorem marginError_nonneg (P : Measure (X × Bool)) (h : X → ℝ) : 0 ≤ marginError P h :=
  measureReal_nonneg

/-- Under a probability measure (or the zero measure) the margin error is at most `1`. -/
@[simp]
theorem marginError_le_one (P : Measure (X × Bool)) [IsZeroOrProbabilityMeasure P]
    (h : X → ℝ) : marginError P h ≤ 1 :=
  measureReal_le_one

/-- The zero score has margin `0` everywhere, so its margin error is the total mass
`P.real univ` (which is `0` for an infinite measure). -/
@[simp]
theorem marginError_zero (P : Measure (X × Bool)) : marginError P 0 = P.real univ := by
  simp [marginError_def]

/-- Under a finite measure, the sign rule `x ↦ decide (0 < h x)` of a score has error mass at
most the margin error of the score: it errs only at points of nonpositive margin. -/
theorem classificationError_le_marginError (P : Measure (X × Bool)) [IsFiniteMeasure P]
    (h : X → ℝ) : classificationError P (fun x ↦ decide (0 < h x)) ≤ marginError P h := by
  rw [classificationError_def, marginError_def]
  exact measureReal_mono fun _ hz ↦ labelSign_mul_nonpos_of_decide_ne hz

/-- When ties are null, `P {z | h z.1 = 0} = 0`, the sign rule `x ↦ decide (0 < h x)` of a score
has error mass equal to the margin error of the score: the two sets of errors differ only at
ties. -/
theorem classificationError_eq_marginError (P : Measure (X × Bool)) {h : X → ℝ}
    (hP : P {z | h z.1 = 0} = 0) :
    classificationError P (fun x ↦ decide (0 < h x)) = marginError P h := by
  rw [classificationError_def, marginError_def]
  refine measureReal_congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hP] with z hz
  have hz : h z.1 ≠ 0 := Set.notMem_ofPred_iff.1 hz
  refine ⟨labelSign_mul_nonpos_of_decide_ne, fun hle hdec ↦ ?_⟩
  cases hy : z.2
  · simp only [hy, decide_eq_false_iff_not, not_lt, labelSign_false, neg_mul, one_mul,
      Left.neg_nonpos_iff] at hdec hle
    exact hz (le_antisymm hdec hle)
  · simp only [hy, decide_eq_true_eq, labelSign_true, one_mul] at hdec hle
    exact hle.not_gt hdec

/-- The set of points of nonpositive margin of a measurable score is measurable. -/
theorem measurableSet_labelSign_mul_nonpos {h : X → ℝ} (hh : Measurable h) :
    MeasurableSet {z : X × Bool | labelSign z.2 * h z.1 ≤ 0} :=
  measurableSet_le (by fun_prop) measurable_const

end MarginError

/-! ### The ramp loss -/

section RampLoss

variable {ρ u : ℝ}

/-- The ramp loss `min 1 (max 0 (1 - u / ρ))` of a margin `u` at margin parameter `ρ`: for
`ρ > 0` it is `1` for `u ≤ 0`, `0` for `u ≥ ρ`, and `1 - u / ρ` in between. For `ρ = 0` it is the
constant `1`, because `u / 0 = 0`. -/
def rampLoss (ρ u : ℝ) : ℝ :=
  min 1 (max 0 (1 - u / ρ))

/-- The defining formula of `rampLoss`. -/
theorem rampLoss_def (ρ u : ℝ) : rampLoss ρ u = min 1 (max 0 (1 - u / ρ)) :=
  (rfl)

/-- The ramp loss is one minus the ramp `TauCeti.ramp 0 ρ`, which for `ρ > 0` rises from `0` at
margin `0` to `1` at margin `ρ` (and is the constant `0` for `ρ = 0`). -/
theorem rampLoss_eq_one_sub_ramp (ρ u : ℝ) : rampLoss ρ u = 1 - ramp 0 ρ u := by
  rw [rampLoss_def, ramp_def, sub_zero, ← min_sub_sub_left, ← max_sub_sub_left, sub_zero,
    sub_self]

/-- The ramp loss is nonnegative. -/
@[simp]
theorem rampLoss_nonneg (ρ u : ℝ) : 0 ≤ rampLoss ρ u := by
  rw [rampLoss_eq_one_sub_ramp]
  exact sub_nonneg.2 (ramp_le_one 0 ρ u)

/-- The ramp loss is at most `1`. -/
@[simp]
theorem rampLoss_le_one (ρ u : ℝ) : rampLoss ρ u ≤ 1 := by
  rw [rampLoss_eq_one_sub_ramp]
  exact sub_le_self 1 (ramp_nonneg 0 ρ u)

/-- The ramp loss takes values in `[0, 1]`. -/
theorem rampLoss_mem_Icc (ρ u : ℝ) : rampLoss ρ u ∈ Icc 0 1 :=
  ⟨rampLoss_nonneg ρ u, rampLoss_le_one ρ u⟩

/-- The ramp loss is bounded by `1` in absolute value. -/
theorem abs_rampLoss_le_one (ρ u : ℝ) : |rampLoss ρ u| ≤ 1 :=
  (abs_of_nonneg (rampLoss_nonneg ρ u)).trans_le (rampLoss_le_one ρ u)

/-- For a nonnegative margin parameter, a nonpositive margin has ramp loss `1`. -/
theorem rampLoss_of_nonpos (hρ : 0 ≤ ρ) (hu : u ≤ 0) : rampLoss ρ u = 1 := by
  rw [rampLoss_eq_one_sub_ramp, ramp_eq_zero hρ hu, sub_zero]

/-- For a positive margin parameter `ρ`, a margin of at least `ρ` has ramp loss `0`. -/
theorem rampLoss_of_le (hρ : 0 < ρ) (hu : ρ ≤ u) : rampLoss ρ u = 0 := by
  rw [rampLoss_eq_one_sub_ramp, ramp_eq_one hρ (by rwa [zero_add]), sub_self]

/-- A margin `u ∈ [0, ρ]` has ramp loss `1 - u / ρ`. -/
theorem rampLoss_of_mem_Icc (hu : u ∈ Icc 0 ρ) : rampLoss ρ u = 1 - u / ρ := by
  rcases (hu.1.trans hu.2).eq_or_lt with rfl | hρ
  · obtain rfl : u = 0 := le_antisymm hu.2 hu.1
    simp [rampLoss_eq_one_sub_ramp]
  · rw [rampLoss_eq_one_sub_ramp, ramp_eq_div hρ (by rwa [zero_add]), sub_zero]

/-- For a positive margin parameter `ρ`, the ramp loss vanishes exactly at margins `u ≥ ρ`. -/
@[simp]
theorem rampLoss_eq_zero_iff (hρ : 0 < ρ) : rampLoss ρ u = 0 ↔ ρ ≤ u := by
  rw [rampLoss_eq_one_sub_ramp, sub_eq_zero, eq_comm, ramp_eq_one_iff hρ, zero_add]

/-- For a positive margin parameter `ρ`, the ramp loss is `1` exactly at nonpositive margins. -/
@[simp]
theorem rampLoss_eq_one_iff (hρ : 0 < ρ) : rampLoss ρ u = 1 ↔ u ≤ 0 := by
  rw [rampLoss_eq_one_sub_ramp, sub_eq_self, ramp_eq_zero_iff hρ]

/-- With margin parameter `0` the ramp loss is the constant `1`. -/
@[simp]
theorem rampLoss_zero_left (u : ℝ) : rampLoss 0 u = 1 := by
  rw [rampLoss_eq_one_sub_ramp, ramp_zero_width, sub_zero]

/-- The tie margin `0` has ramp loss `1` at every margin parameter. -/
@[simp]
theorem rampLoss_zero_right (ρ : ℝ) : rampLoss ρ 0 = 1 := by
  rw [rampLoss_eq_one_sub_ramp, ramp_self, sub_zero]

/-- For a nonzero margin parameter `ρ`, the margin `ρ` has ramp loss `0`. -/
@[simp]
theorem rampLoss_self (hρ : ρ ≠ 0) : rampLoss ρ ρ = 0 := by
  rw [rampLoss_eq_one_sub_ramp, sub_eq_zero, eq_comm]
  simpa using ramp_self_add (s := 0) hρ

/-- For a nonnegative margin parameter, the ramp loss dominates the indicator of a nonpositive
margin: `1{u ≤ 0} ≤ rampLoss ρ u`. -/
theorem indicator_Iic_le_rampLoss (hρ : 0 ≤ ρ) (u : ℝ) :
    (Iic 0).indicator 1 u ≤ rampLoss ρ u :=
  indicator_apply_le' (fun hu ↦ (rampLoss_of_nonpos hρ hu).ge) fun _ ↦ rampLoss_nonneg ρ u

/-- For a positive margin parameter `ρ`, the ramp loss is at most the indicator of a margin at
most `ρ`: `rampLoss ρ u ≤ 1{u ≤ ρ}`. -/
theorem rampLoss_le_indicator_Iic (hρ : 0 < ρ) (u : ℝ) :
    rampLoss ρ u ≤ (Iic ρ).indicator 1 u :=
  le_indicator_apply (fun _ ↦ rampLoss_le_one ρ u) fun hu ↦
    (rampLoss_of_le hρ (not_le.1 hu).le).le

/-- The ramp loss at margin parameter `ρ` is `|ρ|⁻¹`-Lipschitz in the margin (and constant for
`ρ = 0`). -/
theorem lipschitzWith_rampLoss (ρ : ℝ) : LipschitzWith ‖ρ‖₊⁻¹ (rampLoss ρ) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [rampLoss_eq_one_sub_ramp, rampLoss_eq_one_sub_ramp, dist_sub_left]
    exact (lipschitzWith_ramp 0 ρ).dist_le_mul u v

/-- The ramp loss is continuous in the margin. -/
@[fun_prop]
theorem continuous_rampLoss (ρ : ℝ) : Continuous (rampLoss ρ) :=
  (lipschitzWith_rampLoss ρ).continuous

/-- The ramp loss is measurable in the margin. -/
@[fun_prop]
theorem measurable_rampLoss (ρ : ℝ) : Measurable (rampLoss ρ) :=
  (continuous_rampLoss ρ).measurable

/-- For a nonnegative margin parameter the ramp loss decreases as the margin grows. -/
theorem antitone_rampLoss (hρ : 0 ≤ ρ) : Antitone (rampLoss ρ) := fun u v huv ↦ by
  simpa only [rampLoss_eq_one_sub_ramp] using sub_le_sub_left (monotone_ramp 0 hρ huv) 1

/-- At a fixed margin, the ramp loss increases with the margin parameter `ρ > 0`. -/
theorem monotoneOn_rampLoss_left (u : ℝ) : MonotoneOn (fun ρ ↦ rampLoss ρ u) (Ioi 0) := by
  intro ρ hρ ρ' _ hle
  rcases le_total u 0 with hu | hu
  · simp only [rampLoss_of_nonpos (le_of_lt hρ) hu, rampLoss_of_nonpos (hρ.le.trans hle) hu,
      le_refl]
  · simp only [rampLoss_def]
    exact min_le_min_left _ (max_le_max_left _
      (sub_le_sub_left (div_le_div_of_nonneg_left hu hρ hle) _))

end RampLoss

/-- The margin error of a measurable score under a finite measure is at most its expected ramp
loss at any nonnegative margin parameter. -/
theorem marginError_le_integral_rampLoss {X : Type*} [MeasurableSpace X] (P : Measure (X × Bool))
    [IsFiniteMeasure P] {h : X → ℝ} (hh : Measurable h) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    marginError P h ≤ ∫ z, rampLoss ρ (labelSign z.2 * h z.1) ∂P := by
  have hm : Measurable fun z : X × Bool ↦ labelSign z.2 * h z.1 := by fun_prop
  rw [marginError_def, ← integral_indicator_one (measurableSet_labelSign_mul_nonpos hh)]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator
    (measurableSet_labelSign_mul_nonpos hh)) ?_ fun z ↦ ?_
  · exact Integrable.of_mem_Icc 0 1 ((measurable_rampLoss ρ).comp hm).aemeasurable
      (Filter.Eventually.of_forall fun z ↦ rampLoss_mem_Icc ρ _)
  · simpa [indicator_apply] using indicator_Iic_le_rampLoss hρ (labelSign z.2 * h z.1)

/-! ### The empirical margin loss -/

section EmpiricalMarginLoss

open Finset
open scoped BigOperators

variable {X : Type*} {n : ℕ}

/-- The empirical margin loss of a real score `h : X → ℝ` on a sample `z : Fin n → X × Bool`: the
average `n⁻¹ ∑ i, rampLoss ρ (labelSign (z i).2 * h (z i).1)` of the ramp losses of the sample
margins (`0` for the empty sample). -/
def empiricalMarginLoss (ρ : ℝ) (h : X → ℝ) (z : Fin n → X × Bool) : ℝ :=
  empiricalMean (fun w ↦ rampLoss ρ (labelSign w.2 * h w.1)) z

/-- The empirical margin loss is the empirical mean of the ramp loss of the margin. -/
theorem empiricalMarginLoss_eq_empiricalMean (ρ : ℝ) (h : X → ℝ) (z : Fin n → X × Bool) :
    empiricalMarginLoss ρ h z = empiricalMean (fun w ↦ rampLoss ρ (labelSign w.2 * h w.1)) z :=
  (rfl)

/-- The empirical margin loss as the sum of the ramp losses of the sample margins divided by
`n`. -/
theorem empiricalMarginLoss_def (ρ : ℝ) (h : X → ℝ) (z : Fin n → X × Bool) :
    empiricalMarginLoss ρ h z = (∑ i, rampLoss ρ (labelSign (z i).2 * h (z i).1)) / n :=
  empiricalMean_def _ z

/-- The empirical margin loss on the empty sample is `0`. -/
@[simp]
theorem empiricalMarginLoss_fin_zero (ρ : ℝ) (h : X → ℝ) (z : Fin 0 → X × Bool) :
    empiricalMarginLoss ρ h z = 0 :=
  empiricalMean_fin_zero _ z

/-- The empirical margin loss is nonnegative. -/
@[simp]
theorem empiricalMarginLoss_nonneg (ρ : ℝ) (h : X → ℝ) (z : Fin n → X × Bool) :
    0 ≤ empiricalMarginLoss ρ h z := by
  rw [empiricalMarginLoss_eq_empiricalMean, empiricalMean_eq_expect]
  exact expect_nonneg fun i _ ↦ rampLoss_nonneg _ _

/-- The empirical margin loss is at most `1`. -/
@[simp]
theorem empiricalMarginLoss_le_one (ρ : ℝ) (h : X → ℝ) (z : Fin n → X × Bool) :
    empiricalMarginLoss ρ h z ≤ 1 := by
  rw [empiricalMarginLoss_eq_empiricalMean, empiricalMean_eq_expect]
  exact expect_le_of_nonneg zero_le_one fun i _ ↦ rampLoss_le_one _ _

/-- On a fixed sample, the empirical margin loss increases with the margin parameter `ρ > 0`. -/
theorem monotoneOn_empiricalMarginLoss_left (h : X → ℝ) (z : Fin n → X × Bool) :
    MonotoneOn (fun ρ ↦ empiricalMarginLoss ρ h z) (Ioi 0) := fun ρ hρ ρ' hρ' hle ↦ by
  simp only [empiricalMarginLoss_eq_empiricalMean, empiricalMean_eq_expect]
  exact expect_le_expect fun i _ ↦ monotoneOn_rampLoss_left _ hρ hρ' hle

/-- For a nonnegative margin parameter, the empirical error of the sign rule
`x ↦ decide (0 < h x)` is at most the empirical margin loss of the score. -/
theorem empiricalError_le_empiricalMarginLoss {ρ : ℝ} (hρ : 0 ≤ ρ) (h : X → ℝ)
    (z : Fin n → X × Bool) :
    empiricalError (fun x ↦ decide (0 < h x)) z ≤ empiricalMarginLoss ρ h z := by
  rw [empiricalError_eq_empiricalMean, empiricalMean_eq_expect,
    empiricalMarginLoss_eq_empiricalMean, empiricalMean_eq_expect]
  refine expect_le_expect fun i _ ↦ ?_
  split_ifs with hi
  · exact rampLoss_nonneg _ _
  · exact (rampLoss_of_nonpos hρ (labelSign_mul_nonpos_of_decide_ne hi)).ge

/-- For a positive margin parameter `ρ`, the empirical margin loss is at most the fraction of
sample margins that are at most `ρ`. -/
theorem empiricalMarginLoss_le_card_filter_div {ρ : ℝ} (hρ : 0 < ρ) (h : X → ℝ)
    (z : Fin n → X × Bool) :
    empiricalMarginLoss ρ h z ≤
      ((Finset.univ.filter fun i ↦ labelSign (z i).2 * h (z i).1 ≤ ρ).card : ℝ) / n := by
  calc empiricalMarginLoss ρ h z = 𝔼 i, rampLoss ρ (labelSign (z i).2 * h (z i).1) :=
        empiricalMean_eq_expect _ z
    _ ≤ 𝔼 i, if labelSign (z i).2 * h (z i).1 ≤ ρ then (1 : ℝ) else 0 :=
        expect_le_expect fun i _ ↦ by
          simpa [indicator_apply] using rampLoss_le_indicator_Iic hρ (labelSign (z i).2 * h (z i).1)
    _ = _ := by rw [Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_fin]

/-- For a positive margin parameter `ρ`, the empirical margin loss vanishes exactly when every
sample margin is at least `ρ`. -/
@[simp]
theorem empiricalMarginLoss_eq_zero_iff {ρ : ℝ} (hρ : 0 < ρ) {h : X → ℝ}
    {z : Fin n → X × Bool} :
    empiricalMarginLoss ρ h z = 0 ↔ ∀ i, ρ ≤ labelSign (z i).2 * h (z i).1 := by
  rw [empiricalMarginLoss_eq_empiricalMean, empiricalMean_eq_expect,
    expect_eq_zero_iff_of_nonneg fun i _ ↦ rampLoss_nonneg _ _]
  simp [rampLoss_eq_zero_iff hρ]

/-- For a positive margin parameter `ρ`, if every sample margin is at least `ρ`, then the
empirical margin loss vanishes. -/
theorem empiricalMarginLoss_eq_zero_of_le {ρ : ℝ} (hρ : 0 < ρ) {h : X → ℝ}
    {z : Fin n → X × Bool} (hz : ∀ i, ρ ≤ labelSign (z i).2 * h (z i).1) :
    empiricalMarginLoss ρ h z = 0 :=
  (empiricalMarginLoss_eq_zero_iff hρ).2 hz

variable [MeasurableSpace X]

/-- The empirical margin loss of a measurable score is a measurable function of the sample. -/
@[fun_prop]
theorem measurable_empiricalMarginLoss (ρ : ℝ) {h : X → ℝ} (hh : Measurable h) :
    Measurable fun z : Fin n → X × Bool ↦ empiricalMarginLoss ρ h z := by
  simp only [empiricalMarginLoss_eq_empiricalMean]
  exact measurable_empiricalMean (by fun_prop)

/-- The empirical margin loss is unbiased: under an i.i.d. sample of size `n ≠ 0` from a
probability measure `P`, the mean empirical margin loss of a measurable score is its expected
ramp loss. -/
theorem integral_empiricalMarginLoss [NeZero n] (P : Measure (X × Bool))
    [IsZeroOrProbabilityMeasure P] (ρ : ℝ) {h : X → ℝ} (hh : Measurable h) :
    ∫ z, empiricalMarginLoss ρ h z ∂(Measure.pi fun _ : Fin n ↦ P) =
      ∫ w, rampLoss ρ (labelSign w.2 * h w.1) ∂P := by
  simp only [empiricalMarginLoss_eq_empiricalMean]
  exact integral_empiricalMean P (Integrable.of_mem_Icc 0 1 (by fun_prop)
    (Filter.Eventually.of_forall fun w ↦ rampLoss_mem_Icc ρ _))

end EmpiricalMarginLoss

end TauCeti
