/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.InformationTheory.Hamming
public import TauCeti.Statistics.Samples.EmpiricalMean
import Mathlib.Logic.Equiv.Bool
import TauCeti.Data.Set.BoolIndicator
import TauCeti.InformationTheory.Hamming
import TauCeti.MeasureTheory.MeasurableSpace.Ne

/-!
# Classification risk, empirical risk and the ERM inequality

This file fixes the vocabulary of binary classification. Classifiers are maps `h : X → Bool`,
data are pairs in `X × Bool`, and real scores are read against a Boolean label through
`labelSign`, which sends `true` to `1` and `false` to `-1`.

* The error mass `classificationError P h = P.real {z | h z.1 ≠ z.2}` of a classifier under a
  measure `P` on `X × Bool` is the real-valued outer mass of the error set, computed with
  `Measure.real`: an infinite error mass becomes `0`. When `P` is a probability law and `h` is
  measurable, so that the error set is a measurable event, it is the misclassification
  probability `P(h(X) ≠ Y)`. Under a probability measure (or the zero measure) it lies in
  `[0, 1]`; under a finite measure it vanishes exactly when `h z.1 = z.2` for `P`-almost every
  `z`; and under a probability measure the errors of a measurable `h` and of the opposite
  classifier add up to `1`. For a measurable `h` it is the integral of the `0`–`1` loss.
* The empirical error `empiricalError h z` is the fraction of points of a sample
  `z : Fin n → X × Bool` that `h` misclassifies: the Hamming distance between the predicted and
  the observed labels divided by `n`, and the empirical mean of the `0`–`1` loss. It lies in
  `[0, 1]` and vanishes exactly when `h` is consistent with the sample. For a measurable `h` it is
  a measurable function of the sample, integrable under `Measure.pi fun _ ↦ P` for a finite
  measure `P`, and an unbiased estimator of the misclassification probability under an i.i.d.
  sample of size `n ≠ 0` from a probability law.
* The ERM inequality: if `t₀` minimizes an empirical criterion `Rn` up to `ε` and `Rn` is
  uniformly within `D` of the true criterion `R`, then `R t₀` is at most `R t + 2 * D + ε` for
  every competitor `t`. With the risk as criterion and the uniform deviation over a class as
  `D`, this is the excess-risk bound of empirical risk minimization.

## Main definitions

* `TauCeti.labelSign b`: the sign `±1` of a Boolean label.
* `TauCeti.labelUnit`: the same sign as a unit of `ℤ`, an equivalence `Bool ≃ ℤˣ`.
* `TauCeti.classificationError P h`: the real-valued outer mass `P.real {z | h z.1 ≠ z.2}` of the
  error set of `h`; the misclassification probability when `P` is a probability law and `h` is
  measurable.
* `TauCeti.empiricalError h z`: the fraction of the sample `z` that `h` misclassifies.

## Main results

* `TauCeti.labelSign_mul_self`, `TauCeti.labelSign_not`, `TauCeti.sum_labelSign`: the label
  sign squares to `1`, flips under negation of the label, and averages to `0`;
  `TauCeti.sum_labelSign_apply`: each coordinate sign averages to `0` over all sign vectors;
  `TauCeti.measurable_labelSign`; `TauCeti.labelSign_mul_pos_iff`: a positive margin means the
  score has the sign of the label; `TauCeti.labelSign_mul_nonpos_of_decide_ne`: the sign rule
  errs only at nonpositive margins.
* `TauCeti.coe_labelUnit`, `TauCeti.labelUnit_smul`, `TauCeti.expect_comp_labelUnit`: the unit
  sign is the real sign, acts as it on real vector spaces, and transports averages over the sign
  cube `ι → ℤˣ` to averages over sign vectors `ι → Bool`.
* `TauCeti.classificationLoss_mem_Icc`, `Measurable.classificationLoss`,
  `MeasureTheory.Measure.integrable_classificationLoss`: the `0`–`1` loss of a classifier takes
  values in `[0, 1]`, that of a measurable classifier is measurable, and that of a classifier which
  is almost everywhere measurable under the feature marginal is integrable under a finite measure.
* `TauCeti.classificationError_eq_integral`: the error mass of a classifier which is almost
  everywhere measurable under the feature marginal as the integral of the `0`–`1` loss.
* `TauCeti.measurable_classificationError`: under an s-finite measure, the error mass of a
  classifier `H s` depending jointly measurably on a parameter `s` (such as the training sample)
  is measurable in `s`.
* `TauCeti.classificationError_eq_zero_iff`,
  `TauCeti.classificationError_add_classificationError_not`.
* `TauCeti.classificationError_le_add_measureReal_ne`,
  `TauCeti.measureReal_ne_le_classificationError_add`: the two triangle bounds relating the error
  masses of two classifiers to the mass of the set where they disagree.
* `TauCeti.empiricalError_eq_hammingDist`, `TauCeti.empiricalError_eq_empiricalMean`,
  `TauCeti.empiricalError_eq_zero_iff`,
  `TauCeti.empiricalError_comp_perm`, `TauCeti.empiricalError_congr`,
  `TauCeti.measurable_empiricalError`, `TauCeti.integrable_empiricalError`,
  `TauCeti.integral_empiricalError`.
* `TauCeti.le_add_two_mul_add_of_isApproxMin`: the ERM inequality.

The ERM inequality generalizes the first inequality of Devroye–Györfi–Lugosi, Lemma 8.2, to
approximate minimizers and arbitrary criteria.

## References

* L. Devroye, L. Györfi, G. Lugosi, *A Probabilistic Theory of Pattern Recognition*, Springer,
  1996.
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped symmDiff BigOperators

namespace TauCeti

/-! ### The sign of a Boolean label -/

/-- The sign `±1` of a Boolean label: `true ↦ 1` and `false ↦ -1`. -/
def labelSign (b : Bool) : ℝ := if b then 1 else -1

/-- The defining formula of `labelSign`. -/
theorem labelSign_def (b : Bool) : labelSign b = if b then 1 else -1 :=
  (rfl)

/-- The label `true` has sign `1`. -/
@[simp]
theorem labelSign_true : labelSign true = 1 :=
  (rfl)

/-- The label `false` has sign `-1`. -/
@[simp]
theorem labelSign_false : labelSign false = -1 :=
  (rfl)

/-- Negating a label negates its sign. -/
@[simp]
theorem labelSign_not (b : Bool) : labelSign (!b) = -labelSign b := by
  cases b <;> simp

/-- The sign of a label squares to `1`. -/
@[simp]
theorem labelSign_mul_self (b : Bool) : labelSign b * labelSign b = 1 := by
  cases b <;> simp

/-- A score `r` has positive margin `labelSign b * r` exactly when it has the sign of the label:
`0 < r` for `b = true` and `r < 0` for `b = false`. A zero score has margin `0`. -/
@[simp]
theorem labelSign_mul_pos_iff (b : Bool) (r : ℝ) :
    0 < labelSign b * r ↔ if b then 0 < r else r < 0 := by
  cases b <;> simp

/-- If the sign rule `x ↦ decide (0 < u)` disagrees with the label `y`, then the margin
`labelSign y * u` is nonpositive. -/
theorem labelSign_mul_nonpos_of_decide_ne {u : ℝ} {y : Bool} (h : decide (0 < u) ≠ y) :
    labelSign y * u ≤ 0 := by
  cases y <;> simp at h ⊢ <;> linarith

/-- The sign of a label has absolute value `1`. -/
@[simp]
theorem abs_labelSign (b : Bool) : |labelSign b| = 1 := by
  cases b <;> simp

/-- The sign of a label is never `0`; in particular `labelSign` is not the `0`–`1` coding of
labels. -/
@[simp]
theorem labelSign_ne_zero (b : Bool) : labelSign b ≠ 0 := by
  cases b <;> simp

/-- Distinct labels have distinct signs. -/
theorem labelSign_injective : Function.Injective labelSign := by
  intro a b
  cases a <;> cases b <;> norm_num

/-- The label sign is measurable. -/
@[fun_prop]
theorem measurable_labelSign : Measurable labelSign :=
  measurable_of_finite _

/-- The two label signs sum to `0`: a uniform random label has mean sign `0`. -/
theorem sum_labelSign : ∑ b : Bool, labelSign b = 0 := by
  simp

/-- Every coordinate sign averages to `0` over all sign vectors `σ : ι → Bool`. -/
theorem sum_labelSign_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    ∑ σ : ι → Bool, labelSign (σ i) = 0 := by
  have h := Fintype.sum_equiv (Equiv.piCongrRight fun _ : ι => Equiv.boolNot)
    (fun σ => labelSign (σ i)) (fun σ => -labelSign (σ i)) fun σ => by
      simp [Equiv.boolNot]
  rw [Finset.sum_neg_distrib] at h
  linarith

/-- The sign of a Boolean label as a unit of `ℤ`: the equivalence `true ↦ 1`, `false ↦ -1`
between labels and signs. It transports averages over sign vectors `σ : ι → Bool` to averages
over the sign cube `ι → ℤˣ`. -/
def labelUnit : Bool ≃ ℤˣ where
  toFun b := if b then 1 else -1
  invFun u := decide (u = 1)
  left_inv := by decide
  right_inv := by decide

/-- The label `true` has the unit sign `1`. -/
@[simp]
theorem labelUnit_true : labelUnit true = 1 :=
  (rfl)

/-- The label `false` has the unit sign `-1`. -/
@[simp]
theorem labelUnit_false : labelUnit false = -1 :=
  (rfl)

/-- A unit of `ℤ` is the sign of the label `true` exactly when it is `1`. -/
@[simp]
theorem labelUnit_symm_apply (u : ℤˣ) : labelUnit.symm u = decide (u = 1) :=
  (rfl)

/-- The real number underlying the unit sign of a label is its sign `labelSign`. -/
@[simp]
theorem coe_labelUnit (b : Bool) : (((labelUnit b : ℤˣ) : ℤ) : ℝ) = labelSign b := by
  cases b <;> simp

/-- The unit sign of a label acts on a real vector space as the real sign `labelSign`. -/
theorem labelUnit_smul {M : Type*} [AddCommGroup M] [Module ℝ M] (b : Bool) (x : M) :
    labelUnit b • x = labelSign b • x := by
  cases b <;> simp

/-- An average over the sign cube `ι → ℤˣ` is the average over the sign vectors `σ : ι → Bool`
of the same quantity at the unit signs of `σ`. -/
theorem expect_comp_labelUnit {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    [Module ℚ≥0 M] (F : (ι → ℤˣ) → M) :
    𝔼 σ : ι → Bool, F (fun i ↦ labelUnit (σ i)) = 𝔼 ε : ι → ℤˣ, F ε :=
  Fintype.expect_equiv (Equiv.piCongrRight fun _ ↦ labelUnit) _ _ fun _ ↦ rfl

/-! ### Error mass and misclassification probability -/

section ClassificationError

variable {X : Type*} [MeasurableSpace X]

/-- The error mass of a classifier `h : X → Bool` under a measure `P` on `X × Bool`: the
real-valued outer mass `P.real {z | h z.1 ≠ z.2}` of its error set. An infinite error mass
becomes `0`. For a probability law `P` and a measurable `h` the error set is a measurable event
and the error mass is the misclassification probability `P(h(X) ≠ Y)`. -/
def classificationError (P : Measure (X × Bool)) (h : X → Bool) : ℝ :=
  P.real {z | h z.1 ≠ z.2}

/-- The defining formula of `classificationError`. -/
theorem classificationError_def (P : Measure (X × Bool)) (h : X → Bool) :
    classificationError P h = P.real {z | h z.1 ≠ z.2} :=
  (rfl)

/-- The error mass is nonnegative. -/
@[simp]
theorem classificationError_nonneg (P : Measure (X × Bool)) (h : X → Bool) :
    0 ≤ classificationError P h :=
  measureReal_nonneg

/-- Under the zero measure every classifier has error mass `0`. -/
@[simp]
theorem classificationError_zero (h : X → Bool) :
    classificationError (0 : Measure (X × Bool)) h = 0 :=
  measureReal_zero_apply _

/-- Under a probability measure (or the zero measure) the error mass is at most `1`. -/
@[simp]
theorem classificationError_le_one (P : Measure (X × Bool)) [IsZeroOrProbabilityMeasure P]
    (h : X → Bool) : classificationError P h ≤ 1 :=
  measureReal_le_one

/-- Under a finite measure a classifier has error mass `0` exactly when it agrees with the label
almost everywhere: `h z.1 = z.2` for `P`-almost every `z`. -/
@[simp]
theorem classificationError_eq_zero_iff (P : Measure (X × Bool)) [IsFiniteMeasure P]
    (h : X → Bool) : classificationError P h = 0 ↔ ∀ᵐ z ∂P, h z.1 = z.2 := by
  rw [classificationError_def, measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
  simp

/-- The error set of a classifier which is almost everywhere measurable under the feature marginal
is null measurable. -/
private theorem nullMeasurableSet_errorSet {P : Measure (X × Bool)} {h : X → Bool}
    (hh : AEMeasurable h (P.map Prod.fst)) : NullMeasurableSet {z : X × Bool | h z.1 ≠ z.2} P :=
  (nullMeasurableSet_eq_fun (hh.comp_measurable measurable_fst) measurable_snd.aemeasurable).compl

/-- The error set of a measurable classifier is measurable. -/
private theorem measurableSet_errorSet {h : X → Bool} (hh : Measurable h) :
    MeasurableSet {z : X × Bool | h z.1 ≠ z.2} :=
  measurableSet_ne_fun (hh.comp measurable_fst) measurable_snd

omit [MeasurableSpace X] in
/-- The `0`–`1` loss is the indicator of the error set. -/
private theorem classificationLoss_eq_indicator (h : X → Bool) :
    (fun w : X × Bool ↦ if h w.1 = w.2 then (0 : ℝ) else 1) =
      {z : X × Bool | h z.1 ≠ z.2}.indicator 1 := by
  ext w
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, ne_eq, ite_not]

omit [MeasurableSpace X] in
/-- The `0`–`1` loss of a classifier takes values in `[0, 1]`. -/
theorem classificationLoss_mem_Icc (h : X → Bool) (w : X × Bool) :
    (if h w.1 = w.2 then (0 : ℝ) else 1) ∈ Set.Icc 0 1 := by
  split_ifs <;> simp

/-- The `0`–`1` loss of a measurable classifier is measurable. -/
@[fun_prop]
theorem _root_.Measurable.classificationLoss {h : X → Bool} (hh : Measurable h) :
    Measurable fun w : X × Bool ↦ if h w.1 = w.2 then (0 : ℝ) else 1 := by
  rw [classificationLoss_eq_indicator]
  exact measurable_const.indicator (measurableSet_errorSet hh)

/-- The `0`–`1` loss of a classifier which is almost everywhere measurable under the feature
marginal is integrable under a finite measure. -/
theorem _root_.MeasureTheory.Measure.integrable_classificationLoss (P : Measure (X × Bool))
    [IsFiniteMeasure P] {h : X → Bool} (hh : AEMeasurable h (P.map Prod.fst)) :
    Integrable (fun w : X × Bool ↦ if h w.1 = w.2 then (0 : ℝ) else 1) P := by
  rw [classificationLoss_eq_indicator]
  exact (integrable_const (1 : ℝ)).indicator₀ (nullMeasurableSet_errorSet hh)

/-- The error mass of a classifier which is almost everywhere measurable under the feature marginal
is the integral of the `0`–`1` loss. -/
theorem classificationError_eq_integral (P : Measure (X × Bool)) {h : X → Bool}
    (hh : AEMeasurable h (P.map Prod.fst)) :
    classificationError P h = ∫ z, (if h z.1 = z.2 then 0 else 1) ∂P := by
  rw [classificationError_def, classificationLoss_eq_indicator,
    integral_indicator₀ (nullMeasurableSet_errorSet hh)]
  simp

/-- Under an s-finite measure `P`, if the classifier `H s` depends jointly measurably on a
parameter `s`, such as the training sample of a learning rule, then its error mass is a
measurable function of `s`. -/
theorem measurable_classificationError {S : Type*} [MeasurableSpace S] (P : Measure (X × Bool))
    [SFinite P] {H : S → X → Bool} (hH : Measurable (Function.uncurry H)) :
    Measurable fun s ↦ classificationError P (H s) := by
  have hE : MeasurableSet {p : S × (X × Bool) | H p.1 p.2.1 ≠ p.2.2} :=
    measurableSet_ne_fun (hH.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
      (measurable_snd.comp measurable_snd)
  simp only [classificationError_def, Measure.real]
  exact (measurable_measure_prodMk_left hE).ennreal_toReal

/-- Under a probability measure, a measurable classifier and the opposite classifier have
misclassification probabilities adding up to `1`: exactly one of the two errs at each pair. -/
theorem classificationError_add_classificationError_not (P : Measure (X × Bool))
    [IsProbabilityMeasure P] {h : X → Bool} (hh : Measurable h) :
    classificationError P h + classificationError P (fun x ↦ !h x) = 1 := by
  have hc : {z : X × Bool | (!h z.1) ≠ z.2} = {z : X × Bool | h z.1 ≠ z.2}ᶜ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, ne_eq, Bool.not_eq_iff]
  rw [classificationError_def, classificationError_def, hc,
    measureReal_add_measureReal_compl (measurableSet_errorSet hh), probReal_univ]

/-- Under a finite measure, the error mass of `h` is at most that of `g` plus the mass of the
set where the two classifiers disagree. No measurability is needed. -/
theorem classificationError_le_add_measureReal_ne (P : Measure (X × Bool)) [IsFiniteMeasure P]
    (h g : X → Bool) :
    classificationError P h ≤ classificationError P g + P.real {z | h z.1 ≠ g z.1} := by
  -- The triangle inequality for the symmetric differences of the sets where `h`, `g` and the
  -- label are `true`.
  rw [classificationError_def, classificationError_def,
    Set.setOf_ne_eq_symmDiff (fun z : X × Bool ↦ h z.1) Prod.snd,
    Set.setOf_ne_eq_symmDiff (fun z : X × Bool ↦ g z.1) Prod.snd,
    Set.setOf_ne_eq_symmDiff (fun z : X × Bool ↦ h z.1) fun z ↦ g z.1, add_comm]
  exact measureReal_symmDiff_le _

/-- Under a finite measure, the mass of the set where two classifiers disagree is at most the sum
of their error masses. No measurability is needed. -/
theorem measureReal_ne_le_classificationError_add (P : Measure (X × Bool)) [IsFiniteMeasure P]
    (h g : X → Bool) :
    P.real {z | h z.1 ≠ g z.1} ≤ classificationError P h + classificationError P g := by
  -- The triangle inequality for the symmetric differences of the sets where `h`, the label and
  -- `g` are `true`.
  rw [classificationError_def, classificationError_def,
    Set.setOf_ne_eq_symmDiff (fun z : X × Bool ↦ h z.1) Prod.snd,
    Set.setOf_ne_eq_symmDiff (fun z : X × Bool ↦ g z.1) Prod.snd,
    Set.setOf_ne_eq_symmDiff (fun z : X × Bool ↦ h z.1) fun z ↦ g z.1,
    symmDiff_comm {z : X × Bool | g z.1 = true}]
  exact measureReal_symmDiff_le _

end ClassificationError

/-! ### Empirical error -/

section EmpiricalError

variable {X : Type*} {n : ℕ}

/-- The empirical error of a classifier `h : X → Bool` on a sample `z : Fin n → X × Bool`: the
fraction of sample points that `h` misclassifies, that is the Hamming distance between the
predicted and the observed labels divided by `n` (`0` for the empty sample). -/
def empiricalError (h : X → Bool) (z : Fin n → X × Bool) : ℝ :=
  (hammingDist (fun i ↦ h (z i).1) (fun i ↦ (z i).2) : ℝ) / n

/-- The defining formula of `empiricalError`: the number of misclassified sample points divided by
the sample size `n`. -/
theorem empiricalError_def (h : X → Bool) (z : Fin n → X × Bool) :
    empiricalError h z = ((univ.filter fun i ↦ h (z i).1 ≠ (z i).2).card : ℝ) / n :=
  (rfl)

/-- The empirical error is the normalized Hamming distance between the predicted and the observed
labels. -/
theorem empiricalError_eq_hammingDist (h : X → Bool) (z : Fin n → X × Bool) :
    empiricalError h z = (hammingDist (fun i ↦ h (z i).1) (fun i ↦ (z i).2) : ℝ) / n :=
  (rfl)

/-- The empirical error is the empirical mean of the `0`–`1` loss. -/
theorem empiricalError_eq_empiricalMean (h : X → Bool) (z : Fin n → X × Bool) :
    empiricalError h z = empiricalMean (fun w ↦ if h w.1 = w.2 then 0 else 1) z := by
  rw [empiricalError_def, empiricalMean_def, ← sum_boole]
  simp_rw [ne_eq, ite_not]

/-- The empirical error on the empty sample is `0`. -/
@[simp]
theorem empiricalError_fin_zero (h : X → Bool) (z : Fin 0 → X × Bool) : empiricalError h z = 0 := by
  simp [empiricalError_def]

/-- The empirical error is nonnegative. -/
@[simp]
theorem empiricalError_nonneg (h : X → Bool) (z : Fin n → X × Bool) : 0 ≤ empiricalError h z :=
  div_nonneg (Nat.cast_nonneg _) n.cast_nonneg

/-- The empirical error is at most `1`. -/
@[simp]
theorem empiricalError_le_one (h : X → Bool) (z : Fin n → X × Bool) : empiricalError h z ≤ 1 := by
  refine div_le_one_of_le₀ ?_ n.cast_nonneg
  exact_mod_cast hammingDist_le_card_fintype.trans_eq (Fintype.card_fin n)

/-- The empirical error vanishes exactly when the classifier is consistent with the sample. -/
@[simp]
theorem empiricalError_eq_zero_iff (h : X → Bool) (z : Fin n → X × Bool) :
    empiricalError h z = 0 ↔ ∀ i, h (z i).1 = (z i).2 := by
  rcases eq_zero_or_neZero n with rfl | hn
  · simp
  · rw [empiricalError, div_eq_zero_iff, Nat.cast_eq_zero, Nat.cast_eq_zero, hammingDist_eq_zero,
      funext_iff, or_iff_left (NeZero.ne n)]

/-- The empirical error is a symmetric function of the sample. -/
@[simp]
theorem empiricalError_comp_perm (h : X → Bool) (z : Fin n → X × Bool) (σ : Equiv.Perm (Fin n)) :
    empiricalError h (z ∘ σ) = empiricalError h z := by
  rw [empiricalError_eq_hammingDist, empiricalError_eq_hammingDist]
  exact congrArg (fun d : ℕ ↦ (d : ℝ) / n)
    (Equiv.hammingDist_comp σ (fun i ↦ h (z i).1) fun i ↦ (z i).2)

/-- Two classifiers with the same predictions at every sampled feature have the same empirical
error. -/
theorem empiricalError_congr {f g : X → Bool} {z : Fin n → X × Bool}
    (hfg : ∀ i, f (z i).1 = g (z i).1) : empiricalError f z = empiricalError g z := by
  simp only [empiricalError_def, hfg]

/-- On a nonempty sample, the empirical errors of a classifier and of the opposite classifier add
up to `1`. -/
theorem empiricalError_add_empiricalError_not [NeZero n] (h : X → Bool) (z : Fin n → X × Bool) :
    empiricalError h z + empiricalError (fun x ↦ !h x) z = 1 := by
  -- The opposite classifier errs exactly where `h` agrees with the label.
  have hc : (univ.filter fun i ↦ (!h (z i).1) ≠ (z i).2) =
      univ.filter fun i ↦ h (z i).1 = (z i).2 :=
    filter_congr fun i _ ↦ (not_congr Bool.not_eq_iff).trans not_not
  have hcard := card_filter_eq_add_hammingDist (fun i ↦ h (z i).1) fun i ↦ (z i).2
  rw [Fintype.card_fin] at hcard
  rw [empiricalError_eq_hammingDist, empiricalError_def, hc, ← add_div, ← Nat.cast_add, add_comm,
    hcard, div_self (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℝ) ≠ 0)]

variable [MeasurableSpace X]

/-- The empirical error of a measurable classifier is a measurable function of the sample. -/
@[fun_prop]
theorem measurable_empiricalError {h : X → Bool} (hh : Measurable h) :
    Measurable fun z : Fin n → X × Bool ↦ empiricalError h z := by
  simp only [empiricalError_eq_empiricalMean]
  exact measurable_empiricalMean hh.classificationLoss

/-- For a finite measure `P` and a measurable classifier, the empirical error is integrable under
the product measure `Measure.pi fun _ ↦ P`. -/
theorem integrable_empiricalError (P : Measure (X × Bool)) [IsFiniteMeasure P] {h : X → Bool}
    (hh : Measurable h) :
    Integrable (fun z : Fin n → X × Bool ↦ empiricalError h z) (Measure.pi fun _ ↦ P) := by
  simp only [empiricalError_eq_empiricalMean]
  exact integrable_empiricalMean P (P.integrable_classificationLoss hh.aemeasurable)

/-- The empirical error is unbiased: under an i.i.d. sample of size `n ≠ 0` from a probability
measure `P`, the mean empirical error of a measurable classifier is its misclassification
probability. For `n ≠ 0` the same integral identity holds, with both sides `0`, when `P` is the
zero measure. -/
theorem integral_empiricalError [NeZero n] (P : Measure (X × Bool))
    [IsZeroOrProbabilityMeasure P] {h : X → Bool} (hh : Measurable h) :
    ∫ z, empiricalError h z ∂(Measure.pi fun _ : Fin n ↦ P) = classificationError P h := by
  simp only [empiricalError_eq_empiricalMean]
  rw [integral_empiricalMean P (P.integrable_classificationLoss hh.aemeasurable),
    classificationError_eq_integral P hh.aemeasurable]

end EmpiricalError

/-! ### The ERM inequality -/

/-- **The ERM inequality**: if `t₀` minimizes the empirical criterion `Rn` up to `ε` and `Rn` is
uniformly within `D` of the criterion `R`, then the criterion of `t₀` is at most that of every
competitor plus `2 * D + ε`: `R t₀ ≤ R t + 2 * D + ε`. This generalizes the first inequality of
Devroye–Györfi–Lugosi, Lemma 8.2, from exact empirical risk minimizers to approximate minimizers
of arbitrary criteria. -/
theorem le_add_two_mul_add_of_isApproxMin {T : Type*} (R Rn : T → ℝ) (t₀ : T) (D ε : ℝ)
    (hmin : ∀ t, Rn t₀ ≤ Rn t + ε) (hdev : ∀ t, |Rn t - R t| ≤ D) (t : T) :
    R t₀ ≤ R t + 2 * D + ε := by
  have h₀ := abs_le.mp (hdev t₀)
  have h₁ := abs_le.mp (hdev t)
  linarith [hmin t]

end TauCeti
