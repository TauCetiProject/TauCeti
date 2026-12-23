/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Statistics.Learning.SupportVectorMachine.HardMargin

-- Proof-only: measurability of the inner product and the leave-one-out identity.
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import TauCeti.MeasureTheory.Integral.Pi

/-!
# The leave-one-out bound for hard-margin support vector machines

A labelled point is a pair `z = (x, y) : E × ℝ`, `E` a real inner product space, and the affine
classifier `p = (w, b)` errs on it when `y * (⟪w, x⟫ + b) ≤ 0`, ties counted as errors. For a
measure `D` on labelled points, `TauCeti.misclassRisk D p` is the mass of the points on which `p`
errs. This file bounds the expected risk of a hard-margin solution (`TauCeti.IsHardMarginSolution`)
computed from `m ≥ 1` independent points by the expected number of support vectors
(`TauCeti.marginSet`) of a solution computed from `m + 1` points, divided by `m + 1`. The bound
does not depend on the dimension of `E`.

The deterministic part concerns one sample of `m + 1 ≥ 2` points. A solution computed without a
point off the margin still classifies that point correctly
(`TauCeti.IsHardMarginSolution.mul_inner_add_pos_of_comp`), so the number of points misclassified
when left out is at most the number of points on the margin. Integrating, the left side becomes
`m + 1` times the expected risk on `m` points, by `TauCeti.sum_lintegral_eval_removeNth`.

The support vectors counted here are all the points on the margin. A multiplier vector may vanish at
some of them, so this count is at least the number of nonzero multipliers, the support vectors of
Mohri, Rostamizadeh and Talwalkar; it does not depend on a choice of multipliers.

The hypothesis `m ≠ 0` cannot be dropped. If `D` is the unit mass at the point `0` with label `1`,
the solution `(0, -1)` of the empty sample has risk `1`, while the solution `(0, 2)` of the
one-point sample has no margin points. Nor can separability of almost every sample of `m + 1`
points: on the other samples nothing is asked of the learning rule, which may return a pair without
margin points there.

## Main definitions

* `TauCeti.misclassRisk D p`: the mass under `D` of the labelled points on which `p` errs.

## Main results

* `TauCeti.measurable_misclassRisk`: the misclassification risk is measurable in the classifier.
* `TauCeti.IsHardMarginSolution.card_filter_nonpos_le_card_marginSet`: the number of points
  misclassified when left out is at most the number of points on the margin.
* `TauCeti.lintegral_misclassRisk_le_of_ae`: the leave-one-out bound for arbitrary real labels, for
  classifiers that are solutions almost everywhere.
* `TauCeti.lintegral_misclassRisk_le`: the leave-one-out bound for labels `±1` and a learning rule
  that solves the hard-margin problem on every feasible sample with such labels.

## References

* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT
  Press, 2018, §5.2.4, Lemma 5.3 and Theorem 5.4, p. 86.
-/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

section Risk

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The misclassification risk of the affine classifier `p = (w, b)` under a measure `D` on
labelled points: the mass of the `(x, y)` with `y * (⟪w, x⟫ + b) ≤ 0`. Ties count as errors. -/
noncomputable def misclassRisk (D : Measure (E × ℝ)) (p : E × ℝ) : ℝ≥0∞ :=
  D {z | z.2 * (⟪p.1, z.1⟫ + p.2) ≤ 0}

/-- The defining formula of the misclassification risk. -/
theorem misclassRisk_def (D : Measure (E × ℝ)) (p : E × ℝ) :
    misclassRisk D p = D {z | z.2 * (⟪p.1, z.1⟫ + p.2) ≤ 0} :=
  (rfl)

/-- Scaling a classifier by a positive number does not change its misclassification risk. -/
@[simp]
theorem misclassRisk_smul_of_pos (D : Measure (E × ℝ)) (p : E × ℝ) {c : ℝ} (hc : 0 < c) :
    misclassRisk D (c • p) = misclassRisk D p := by
  have h (z : E × ℝ) : z.2 * (⟪(c • p).1, z.1⟫ + (c • p).2) =
      c * (z.2 * (⟪p.1, z.1⟫ + p.2)) := by
    simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul]
    ring
  simp only [misclassRisk_def, h, ← not_lt, mul_pos_iff_of_pos_left hc]

/-- The misclassification risk is measurable in the classifier. -/
theorem measurable_misclassRisk [OpensMeasurableSpace E] [SecondCountableTopology E]
    (D : Measure (E × ℝ)) [SFinite D] : Measurable (misclassRisk D) := by
  have hB : MeasurableSet {q : (E × ℝ) × (E × ℝ) | q.2.2 * (⟪q.1.1, q.2.1⟫ + q.1.2) ≤ 0} := by
    refine measurableSet_le ?_ measurable_const
    fun_prop
  -- The section of this set at a classifier `p` is, by definition, the error set of `p`.
  exact measurable_measure_prodMk_left hB

end Risk

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

/-- **The leave-one-out count.** Let `p` be a hard-margin solution of a sample of `m + 1 ≥ 2`
points and, for every `i`, let `q i` be one of the sample without its `i`-th point. Then the number
of `i` such that `q i` misclassifies the `i`-th point is at most the number of points on the margin
of `p`. The labels are arbitrary real numbers. -/
theorem IsHardMarginSolution.card_filter_nonpos_le_card_marginSet (hm : m ≠ 0)
    {x : Fin (m + 1) → E} {y : Fin (m + 1) → ℝ} {p : E × ℝ} (hp : IsHardMarginSolution x y p)
    {q : Fin (m + 1) → E × ℝ}
    (hq : ∀ i, IsHardMarginSolution (x ∘ i.succAbove) (y ∘ i.succAbove) (q i)) :
    ({i | y i * (⟪(q i).1, x i⟫ + (q i).2) ≤ 0} : Finset (Fin (m + 1))).card ≤
      (marginSet x y p).card := by
  have : NeZero m := ⟨hm⟩
  refine Finset.card_le_card fun i hi => by_contra fun him => ?_
  rw [Finset.mem_filter_univ] at hi
  refine hi.not_gt (hp.mul_inner_add_pos_of_comp (fun j hj => ?_) (hq i) i)
  rw [Fin.range_succAbove, mem_compl_singleton_iff]
  rintro rfl
  exact him hj

variable [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]

/-- The leave-one-out bound for a measurable `A`, with the hypothesis on `A` stated for the
subsamples of a sample of `m + 1` points. -/
private theorem lintegral_misclassRisk_le_of_measurable (D : Measure (E × ℝ)) [SigmaFinite D]
    (hm : m ≠ 0) {A : (Fin m → E × ℝ) → E × ℝ} (hAm : Measurable A)
    {A' : (Fin (m + 1) → E × ℝ) → E × ℝ}
    (hA : ∀ᵐ S ∂Measure.pi fun _ : Fin (m + 1) => D, ∀ i : Fin (m + 1),
      IsHardMarginSolution (fun j => (i.removeNth S j).1) (fun j => (i.removeNth S j).2)
        (A (i.removeNth S)))
    (hA' : ∀ᵐ S ∂Measure.pi fun _ : Fin (m + 1) => D,
      IsHardMarginSolution (fun i => (S i).1) (fun i => (S i).2) (A' S)) :
    ∫⁻ S, misclassRisk D (A S) ∂(Measure.pi fun _ : Fin m => D) ≤
      (∫⁻ S, ((marginSet (fun i => (S i).1) (fun i => (S i).2) (A' S)).card : ℝ≥0∞)
        ∂(Measure.pi fun _ : Fin (m + 1) => D)) / (m + 1) := by
  -- The pairs of a labelled point and a sample whose classifier errs on that point.
  let B : Set ((E × ℝ) × (Fin m → E × ℝ)) :=
    {z | z.1.2 * (⟪(A z.2).1, z.1.1⟫ + (A z.2).2) ≤ 0}
  have hB : MeasurableSet B := by
    refine measurableSet_le ?_ measurable_const
    fun_prop
  have hrisk : ∫⁻ S, misclassRisk D (A S) ∂(Measure.pi fun _ : Fin m => D) =
      ∫⁻ z, B.indicator 1 z ∂D.prod (Measure.pi fun _ : Fin m => D) := by
    rw [lintegral_indicator_one hB, Measure.prod_apply_symm hB]
    exact lintegral_congr fun S => misclassRisk_def D (A S)
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm, hrisk,
    ← sum_lintegral_eval_removeNth, ← lintegral_finsetSum]
  · refine lintegral_mono_ae ?_
    filter_upwards [hA, hA'] with S hS hS'
    have hcount := hS'.card_filter_nonpos_le_card_marginSet hm hS
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 hcount)
    simp [B, indicator_apply]
  · intro i _
    simpa only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_symm_apply] using (measurable_one.indicator hB).comp
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => E × ℝ) i).measurable

/-- **The leave-one-out bound**, for arbitrary real labels. Let `D` be a σ-finite measure on
labelled points and `m ≠ 0`. Let `A` be an almost everywhere measurable map giving a hard-margin
solution of almost every feasible sample of `m` points, and `A'` a map, not necessarily measurable,
giving one of almost every sample of `m + 1` points; in particular almost every such sample is
feasible. Then the integral of the misclassification risk of `A` over the samples of `m` points is
at most the integral of the number of margin points of `A'` over the samples of `m + 1` points,
divided by `m + 1`. -/
theorem lintegral_misclassRisk_le_of_ae (D : Measure (E × ℝ)) [SigmaFinite D] (hm : m ≠ 0)
    {A : (Fin m → E × ℝ) → E × ℝ} (hAm : AEMeasurable A (Measure.pi fun _ : Fin m => D))
    {A' : (Fin (m + 1) → E × ℝ) → E × ℝ}
    (hA : ∀ᵐ S ∂Measure.pi fun _ : Fin m => D,
      (hardFeasible (fun i => (S i).1) (fun i => (S i).2)).Nonempty →
        IsHardMarginSolution (fun i => (S i).1) (fun i => (S i).2) (A S))
    (hA' : ∀ᵐ S ∂Measure.pi fun _ : Fin (m + 1) => D,
      IsHardMarginSolution (fun i => (S i).1) (fun i => (S i).2) (A' S)) :
    ∫⁻ S, misclassRisk D (A S) ∂(Measure.pi fun _ : Fin m => D) ≤
      (∫⁻ S, ((marginSet (fun i => (S i).1) (fun i => (S i).2) (A' S)).card : ℝ≥0∞)
        ∂(Measure.pi fun _ : Fin (m + 1) => D)) / (m + 1) := by
  have hmk : ∫⁻ S, misclassRisk D (A S) ∂(Measure.pi fun _ : Fin m => D) =
      ∫⁻ S, misclassRisk D (hAm.mk A S) ∂(Measure.pi fun _ : Fin m => D) :=
    lintegral_congr_ae (hAm.ae_eq_mk.fun_comp (misclassRisk D))
  rw [hmk]
  refine lintegral_misclassRisk_le_of_measurable D hm hAm.measurable_mk ?_ hA'
  -- Removing a point maps null sets to null sets, so almost every sample of `m + 1` points has
  -- only subsamples on which `A` is a solution.
  have hrem (i : Fin (m + 1)) : QuasiMeasurePreserving (fun S => i.removeNth S)
      (Measure.pi fun _ : Fin (m + 1) => D) (Measure.pi fun _ : Fin m => D) := by
    simpa only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_symm_apply] using Measure.quasiMeasurePreserving_snd.comp
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => D) i).quasiMeasurePreserving
  filter_upwards [hA', ae_all_iff.2 fun i => (hrem i).ae (hA.and hAm.ae_eq_mk)] with S hS hSA i
  rw [← (hSA i).2]
  exact (hSA i).1 ⟨A' S, mem_hardFeasible.2 fun j =>
    mem_hardFeasible.1 hS.mem_hardFeasible (i.succAbove j)⟩

/-- **The leave-one-out bound** for a hard-margin learning rule. Let `D` be a σ-finite measure on
labelled points whose labels are `±1` almost everywhere, let `m ≠ 0`, and suppose that almost every
sample of `m + 1` points is separable. Let `A` give, for every sample size `n`, a map returning a
hard-margin solution of every feasible sample of `n` points with labels `±1`, measurable for
`n = m`. Then the expected misclassification risk of the classifier learned from `m` points is at
most the expected number of support vectors of the one learned from `m + 1` points, divided by
`m + 1`. -/
theorem lintegral_misclassRisk_le (D : Measure (E × ℝ)) [SigmaFinite D]
    (hlab : ∀ᵐ z ∂D, z.2 = 1 ∨ z.2 = -1) (hm : m ≠ 0) (A : (n : ℕ) → (Fin n → E × ℝ) → E × ℝ)
    (hAm : Measurable (A m))
    (hA : ∀ n (S : Fin n → E × ℝ), (∀ i, (S i).2 = 1 ∨ (S i).2 = -1) →
      (hardFeasible (fun i => (S i).1) (fun i => (S i).2)).Nonempty →
        IsHardMarginSolution (fun i => (S i).1) (fun i => (S i).2) (A n S))
    (hsep : ∀ᵐ S ∂Measure.pi fun _ : Fin (m + 1) => D,
      (hardFeasible (fun i => (S i).1) (fun i => (S i).2)).Nonempty) :
    ∫⁻ S, misclassRisk D (A m S) ∂(Measure.pi fun _ : Fin m => D) ≤
      (∫⁻ S, ((marginSet (fun i => (S i).1) (fun i => (S i).2) (A (m + 1) S)).card : ℝ≥0∞)
        ∂(Measure.pi fun _ : Fin (m + 1) => D)) / (m + 1) := by
  have hlabels (n : ℕ) :
      ∀ᵐ S ∂Measure.pi fun _ : Fin n => D, ∀ i, (S i).2 = 1 ∨ (S i).2 = -1 :=
    Measure.ae_pi_of_ae fun _ => hlab
  refine lintegral_misclassRisk_le_of_ae D hm hAm.aemeasurable ((hlabels m).mono (hA m)) ?_
  filter_upwards [hlabels (m + 1), hsep] with S hS hfeas using hA (m + 1) S hS hfeas

end TauCeti
