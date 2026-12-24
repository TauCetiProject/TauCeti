/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Analysis.InnerProductSpace.HardMargin

-- Proof-only: measurability of the inner product, Tonelli's theorem on finite sums, and the
-- uniqueness of the hard-margin solution.
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Statistics.Learning.SupportVectorMachine.HardMargin

/-!
# The expected risk of the hard-margin classifier and its support vectors

Let `D` be a measure on labelled points `(x, y) : E × ℝ` of a real inner product space. A pair
`p = (w, b)` classifies `(x, y)` wrongly when `y * (⟪w, x⟫ + b) ≤ 0`, ties counting as errors, and
its *misclassification risk* `TauCeti.misclassRisk D p` is the `D`-mass of these points. A
*hard-margin rule* returns, on every sample with labels `±1` whose hard-margin problem is feasible,
a solution of that problem (`TauCeti.IsHardMarginSolution`); such measurable rules exist by
`TauCeti.exists_measurable_isHardMarginSolution`.

This file proves the leave-one-out bound for the hard-margin support vector machine: for a
σ-finite `D` with labels `±1` almost everywhere, `m ≥ 1`, and almost every sample of `m + 1`
points separable, the integral over samples `S` of `m` points of the risk of the classifier
learned from `S` is at most the integral over samples of `m + 1` points of the number of support
vectors (the points on the margin, `TauCeti.marginSet`) of the classifier learned from them,
divided by `m + 1`. Samples are tuples `Fin m → E × ℝ` under the product measure
`Measure.pi fun _ ↦ D`, so `D` need not be a probability measure and the labels may be random.

The proof has a deterministic and a probabilistic half. Deterministically, let `S` have `m + 1`
points with labels `±1` and a hard-margin solution `p`, and leave out its `i`-th point. If both
labels occur and `i` is off the margin of `p`, then `p` solves the smaller problem too
(`TauCeti.IsHardMarginSolution.comp`), and it is its only solution, as its weight vector is
nonzero (`TauCeti.IsHardMarginSolution.unique`); it classifies the point left out correctly. If a
single label `c` occurs, every solution for the `m ≥ 1` remaining points is some `(0, b)` with
`1 ≤ c * b`, which also classifies the point left out correctly. So at most `#marginSet p` points
are misclassified when left out. Probabilistically, the point left out and the remaining points of
a sample of `m + 1` points are independent with laws `D` and `Measure.pi fun _ ↦ D`
(`MeasureTheory.measurePreserving_piFinSuccAbove`), so by Tonelli's theorem the expected number of
misclassified points left out is `m + 1` times the expected risk of the classifier learned from
`m` points.

## Main definitions

* `TauCeti.misclassRisk D p`: the `D`-mass of the labelled points that `p` misclassifies.

## Main results

* `TauCeti.card_filter_removeNth_le_card_marginSet`: for a sample with labels `±1` and a
  hard-margin solution `p`, the points misclassified by a hard-margin rule applied to the other
  points number at most the points on the margin of `p`.
* `TauCeti.lintegral_card_filter_removeNth_eq`: the expected number of points misclassified by a
  measurable rule applied to the other points of a sample of `m + 1` points is `m + 1` times the
  expected risk of the rule on samples of `m` points.
* `TauCeti.lintegral_misclassRisk_le`: the leave-one-out bound.

## References

* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT
  Press, 2018, §5.2.4: Definition 5.2, p. 85, Lemma 5.3, Theorem 5.4 and (5.21), p. 86. They treat
  a probability distribution on `ℝ^N` with deterministic labels and count the points with a
  positive multiplier; here every point on the margin is counted, so the bound does not depend on
  a choice of multipliers.
-/

public section

open Finset MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

section Risk

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The misclassification risk of the pair `p = (w, b)` under a measure `D` on labelled points:
the `D`-mass of the points `(x, y)` with `y * (⟪w, x⟫ + b) ≤ 0`. Ties count as errors. -/
noncomputable def misclassRisk (D : Measure (E × ℝ)) (p : E × ℝ) : ℝ≥0∞ :=
  D {z | z.2 * (⟪p.1, z.1⟫ + p.2) ≤ 0}

/-- The misclassification risk is the mass of the misclassified points. -/
theorem misclassRisk_def (D : Measure (E × ℝ)) (p : E × ℝ) :
    misclassRisk D p = D {z | z.2 * (⟪p.1, z.1⟫ + p.2) ≤ 0} :=
  (rfl)

end Risk

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The deterministic step -/

/-- **Points misclassified when left out lie on the margin.** Let `S` be a sample of `m + 1 ≥ 2`
points with labels `±1`, `p` a hard-margin solution for `S`, and `A` a map returning a hard-margin
solution on every sample of `m` points with labels `±1` and a feasible problem. Then the number of
indices `i` such that the classifier `A` learns from the other points misclassifies the `i`-th
point is at most the number of points on the margin of `p`. -/
theorem card_filter_removeNth_le_card_marginSet {m : ℕ} (hm : m ≠ 0)
    {A : (Fin m → E × ℝ) → E × ℝ}
    (hA : ∀ T : Fin m → E × ℝ, (∀ j, (T j).2 = 1 ∨ (T j).2 = -1) →
      (hardFeasible (fun j ↦ (T j).1) (fun j ↦ (T j).2)).Nonempty →
      IsHardMarginSolution (fun j ↦ (T j).1) (fun j ↦ (T j).2) (A T))
    {S : Fin (m + 1) → E × ℝ} (hy : ∀ i, (S i).2 = 1 ∨ (S i).2 = -1) {p : E × ℝ}
    (hp : IsHardMarginSolution (fun i ↦ (S i).1) (fun i ↦ (S i).2) p) :
    #{i | (S i).2 * (⟪(A (Fin.removeNth i S)).1, (S i).1⟫ + (A (Fin.removeNth i S)).2) ≤ 0} ≤
      #(marginSet (fun i ↦ (S i).1) (fun i ↦ (S i).2) p) := by
  by_cases hboth : (∃ i, (S i).2 = 1) ∧ ∃ i, (S i).2 = -1
  · -- Both labels: a point off the margin can be left out without changing the solution.
    obtain ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩ := hboth
    have hw : p.1 ≠ 0 := fst_ne_zero_of_mem_hardFeasible hp.mem_hardFeasible (i := i₂) (j := i₁)
      (by rw [hi₂]; norm_num) (by rw [hi₁]; norm_num)
    refine card_le_card fun i hi ↦ ?_
    rw [mem_filter] at hi
    by_contra hni
    -- `Fin.removeNth i S` is `S ∘ i.succAbove` by definition.
    have hpT : IsHardMarginSolution (fun j ↦ (Fin.removeNth i S j).1)
        (fun j ↦ (Fin.removeNth i S j).2) p :=
      hp.comp (Fin.succAbove_right_injective (p := i)) fun k hk ↦
        Fin.exists_succAbove_eq fun hki ↦ hni (hki ▸ hk)
    have hAT := hA (Fin.removeNth i S) (fun j ↦ hy _) ⟨p, hpT.mem_hardFeasible⟩
    rw [← hpT.unique hAT hw] at hi
    linarith [mem_hardFeasible.1 hp.mem_hardFeasible i, hi.2]
  · -- A single label `c`: a solution for the remaining points is some `(0, b)` with `1 ≤ c * b`.
    have hc : ∀ i, (S i).2 = (S 0).2 := fun i ↦ by
      rcases hy i with h | h <;> rcases hy 0 with h0 | h0
      · rw [h, h0]
      · exact absurd ⟨⟨i, h⟩, ⟨0, h0⟩⟩ hboth
      · exact absurd ⟨⟨0, h0⟩, ⟨i, h⟩⟩ hboth
      · rw [h, h0]
    have hcc : (S 0).2 * (S 0).2 = 1 := by rcases hy 0 with h | h <;> rw [h] <;> norm_num
    refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ ↦ ?_)).trans_le (Nat.zero_le _)
    have hfe : ((0 : E), (S 0).2) ∈
        hardFeasible (fun j ↦ (Fin.removeNth i S j).1) (fun j ↦ (Fin.removeNth i S j).2) :=
      mem_hardFeasible.2 fun j ↦ by
        rw [inner_zero_left, zero_add, Fin.removeNth_apply, hc, hcc]
    have hAT := hA (Fin.removeNth i S) (fun j ↦ hy _) ⟨_, hfe⟩
    have h0 : (A (Fin.removeNth i S)).1 = 0 :=
      norm_le_zero_iff.1 ((hAT.norm_le hfe).trans_eq norm_zero)
    have h1 := mem_hardFeasible.1 hAT.mem_hardFeasible ⟨0, Nat.pos_of_ne_zero hm⟩
    rw [h0, inner_zero_left, zero_add, Fin.removeNth_apply, hc] at h1
    rw [h0, inner_zero_left, zero_add, hc, not_le]
    linarith

/-! ### The probabilistic step -/

variable [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]

/-- **The expected leave-one-out error.** For a σ-finite measure `D` on labelled points and a
measurable map `A` from samples of `m` points to pairs, the expected number of indices `i` such
that the classifier `A` learns from the other points of a sample of `m + 1` points misclassifies
its `i`-th point is `m + 1` times the expected risk of the classifier `A` learns from a sample of
`m` points. -/
theorem lintegral_card_filter_removeNth_eq (D : Measure (E × ℝ)) [SigmaFinite D] {m : ℕ}
    {A : (Fin m → E × ℝ) → E × ℝ} (hA : Measurable A) :
    ∫⁻ S, (#{i | (S i).2 * (⟪(A (Fin.removeNth i S)).1, (S i).1⟫ +
        (A (Fin.removeNth i S)).2) ≤ 0} : ℝ≥0∞) ∂Measure.pi (fun _ : Fin (m + 1) ↦ D) =
      (m + 1) * ∫⁻ T, misclassRisk D (A T) ∂Measure.pi (fun _ : Fin m ↦ D) := by
  -- The pairs (point, sample) such that the classifier learned from the sample misclassifies
  -- the point.
  set B : Set ((E × ℝ) × (Fin m → E × ℝ)) := {q | q.1.2 * (⟪(A q.2).1, q.1.1⟫ + (A q.2).2) ≤ 0}
  have hBs : MeasurableSet B := measurableSet_le (by fun_prop) measurable_const
  have hB : Measurable (B.indicator (1 : (E × ℝ) × (Fin m → E × ℝ) → ℝ≥0∞)) :=
    measurable_one.indicator hBs
  set e := fun i ↦ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ E × ℝ) i
  have hcount (S : Fin (m + 1) → E × ℝ) :
      (#{i | (S i).2 * (⟪(A (Fin.removeNth i S)).1, (S i).1⟫ + (A (Fin.removeNth i S)).2) ≤ 0} :
        ℝ≥0∞) = ∑ i, B.indicator 1 (e i S) := by
    rw [natCast_card_filter]
    refine sum_congr rfl fun i _ ↦ ?_
    simp [e, B, Set.indicator_apply]
  -- Leaving out the `i`-th point splits the sample into a point and a sample of `m` points,
  -- independent with laws `D` and `Measure.pi fun _ ↦ D`.
  have hi (i : Fin (m + 1)) : ∫⁻ S, B.indicator 1 (e i S) ∂Measure.pi (fun _ ↦ D) =
      ∫⁻ T, misclassRisk D (A T) ∂Measure.pi (fun _ : Fin m ↦ D) := by
    rw [(measurePreserving_piFinSuccAbove (fun _ ↦ D) i).lintegral_comp hB,
      lintegral_prod_symm' _ hB]
    refine lintegral_congr fun T ↦ ?_
    -- `misclassRisk D (A T)` is the `D`-mass of the slice of `B` at `T`.
    calc ∫⁻ z, B.indicator 1 (z, T) ∂D = ∫⁻ z, ((·, T) ⁻¹' B).indicator 1 z ∂D :=
          lintegral_congr fun z ↦ by rw [← Set.indicator_comp_right (·, T), Pi.one_comp]
      _ = misclassRisk D (A T) := lintegral_indicator_one (hBs.preimage measurable_prodMk_right)
  simp_rw [hcount]
  rw [lintegral_finsetSum (f := fun i S ↦ B.indicator 1 (e i S)) _
    fun i _ ↦ hB.comp (e i).measurable]
  simp_rw [hi]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rfl

/-- **The leave-one-out bound for the hard-margin support vector machine.** Let `D` be a σ-finite
measure on labelled points whose labels are `±1` almost everywhere, let `m ≥ 1`, and let almost
every sample of `m + 1` points have a feasible hard-margin problem. Let `A` be a hard-margin rule:
`A n S` solves the hard-margin problem for every sample `S` of `n` points with labels `±1` and a
feasible problem, with `A m` measurable. Then the expected risk of the classifier `A m` learns
from `m` points is at most the expected number of points on the margin of the classifier
`A (m + 1)` learns from `m + 1` points, divided by `m + 1`. -/
theorem lintegral_misclassRisk_le {D : Measure (E × ℝ)} [SigmaFinite D]
    (hD : ∀ᵐ z ∂D, z.2 = 1 ∨ z.2 = -1) {m : ℕ} (hm : m ≠ 0)
    (hsep : ∀ᵐ S ∂Measure.pi (fun _ : Fin (m + 1) ↦ D),
      (hardFeasible (fun i ↦ (S i).1) (fun i ↦ (S i).2)).Nonempty)
    (A : ∀ n, (Fin n → E × ℝ) → E × ℝ) (hAm : Measurable (A m))
    (hA : ∀ n (S : Fin n → E × ℝ), (∀ i, (S i).2 = 1 ∨ (S i).2 = -1) →
      (hardFeasible (fun i ↦ (S i).1) (fun i ↦ (S i).2)).Nonempty →
      IsHardMarginSolution (fun i ↦ (S i).1) (fun i ↦ (S i).2) (A n S)) :
    ∫⁻ S, misclassRisk D (A m S) ∂Measure.pi (fun _ : Fin m ↦ D) ≤
      (∫⁻ S, (#(marginSet (fun i ↦ (S i).1) (fun i ↦ (S i).2) (A (m + 1) S)) : ℝ≥0∞)
        ∂Measure.pi (fun _ : Fin (m + 1) ↦ D)) / (m + 1) := by
  have hy : ∀ᵐ S ∂Measure.pi (fun _ : Fin (m + 1) ↦ D), ∀ i, (S i).2 = 1 ∨ (S i).2 = -1 :=
    ae_all_iff.2 fun i ↦
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin (m + 1) ↦ D) (i := i)).eventually hD
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm,
    ← lintegral_card_filter_removeNth_eq D hAm]
  refine lintegral_mono_ae ?_
  filter_upwards [hsep, hy] with S hS hSy
  exact_mod_cast card_filter_removeNth_le_card_marginSet hm (hA m) hSy (hA (m + 1) S hSy hS)

end TauCeti
