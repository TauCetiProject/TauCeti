/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Learning.Stability.Average
import TauCeti.Probability.McDiarmid.Basic

/-!
# Generalization of stable learning algorithms

A learning algorithm is represented by its loss `L S z` at the test point `z` after training on the
sample `S : Fin n → Z`. Its generalization gap on `S` is the risk `∫ z, L S z ∂P` minus the
empirical mean `empiricalMean (L S) S` of the loss over the training sample.

The algorithm is `β`-uniformly stable if replacing one training point changes every loss by at most
`β`: `|L (Function.update S i w) z - L S z| ≤ β` for all `S`, `i`, `w` and `z`. For such an
algorithm with jointly measurable loss in `[0, M]` and `δ > 0`, with probability at least `1 - δ`
over an i.i.d. sample of size `n ≥ 1`, the risk is at most the empirical mean plus
`β + (2 n β + M) √(log (1 / δ) / (2 n))`
(Bousquet and Elisseeff; Mohri, Rostamizadeh and Talwalkar, Theorem 14.2). Two facts give this
bound. The expected gap is the average stability `MeasureTheory.Measure.averageStability`, the mean
effect on the loss at a fresh point of putting that point into the sample (Hardt and Recht,
Proposition 7), hence at most `β`. And one training point changes the gap by at most `2 β + M / n`,
so that the bounded-differences inequality applies.

## Main results

* `TauCeti.abs_integral_sub_empiricalMean_update_sub_le`: the bounded differences of the gap.
* `TauCeti.stable_generalization`: the high-probability bound.

## References

* O. Bousquet and A. Elisseeff, *Stability and generalization*, J. Mach. Learn. Res. 2 (2002),
  499–526.
* M. Hardt and B. Recht, *Patterns, Predictions, and Actions*, Princeton University Press, 2022,
  Chapter 6, Proposition 7.
* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT
  Press, 2018, Definition 14.1 and Theorem 14.2, pp. 334–335.

The proof of the high-probability bound is adapted from B. Braams, `lean-CKSD`
(<https://github.com/bjbraams/lean-CKSD>), `CKSD/Learning/Generalization/Stability.lean`.
-/

public section

open MeasureTheory Set Function

namespace TauCeti

variable {Z : Type*} [MeasurableSpace Z] {P : Measure Z} {n : ℕ} {L : (Fin n → Z) → Z → ℝ}
  {M β : ℝ}

/-- **Bounded differences of the generalization gap.** If replacing the `i`-th training point by `w`
changes every loss by at most `β`, both loss sections are integrable, and the updated predictor's
losses at `w` and `S i` differ by at most `M`, then the replacement changes the gap by at most
`2 β + M / n`. -/
theorem abs_integral_sub_empiricalMean_update_sub_le [IsZeroOrProbabilityMeasure P]
    {S : Fin n → Z} {i : Fin n} {w : Z}
    (hS : Integrable (L S) P) (hS' : Integrable (L (update S i w)) P)
    (hLM : |L (update S i w) w - L (update S i w) (S i)| ≤ M)
    (hβ : ∀ z, |L (update S i w) z - L S z| ≤ β) :
    |(∫ z, L (update S i w) z ∂P - empiricalMean (L (update S i w)) (update S i w)) -
      (∫ z, L S z ∂P - empiricalMean (L S) S)| ≤ 2 * β + M / n := by
  have hne : NeZero n := ⟨(Fin.pos i).ne'⟩
  set T := update S i w
  have hrisk : |∫ z, L T z ∂P - ∫ z, L S z ∂P| ≤ β := by
    rw [← integral_sub hS' hS]
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun z ↦
      (Real.norm_eq_abs _).trans_le (hβ z))).trans ?_
    exact mul_le_of_le_one_right ((abs_nonneg _).trans (hβ w)) measureReal_le_one
  -- The empirical mean changes through the replaced point and through the predictor
  have hpoint : |empiricalMean (L T) T - empiricalMean (L T) S| ≤ M / n := by
    rw [empiricalMean_update_sub, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right hLM (Nat.cast_nonneg _)
  have hpred : |empiricalMean (L T) S - empiricalMean (L S) S| ≤ β := by
    have h : empiricalMean (L T) S - empiricalMean (L S) S =
        empiricalMean (fun z ↦ L T z - L S z) S := by
      simp only [empiricalMean_def, Finset.sum_sub_distrib, sub_div]
    rw [h]
    exact abs_empiricalMean_le_of_abs_le S fun j ↦ hβ (S j)
  rw [abs_le] at hrisk hpoint hpred ⊢
  constructor <;> linarith

/-- **Generalization of uniformly stable algorithms.** Let `L S z` be jointly measurable with
values in `[0, M]`, assume replacing one point changes each loss by at most `β`, and let `S` be an
i.i.d. sample of size `n ≥ 1`. Then, for `δ > 0`, with probability at least `1 - δ` the risk is at
most the empirical mean of the loss plus `β + (2 n β + M) √(log (1 / δ) / (2 n))`. For `δ ≥ 1` the
statement is trivial. -/
theorem stable_generalization [IsProbabilityMeasure P] (hn : 0 < n)
    (hL : Measurable (uncurry L)) (hLM : ∀ S z, L S z ∈ Icc 0 M)
    (hβ : ∀ S i w z, |L (update S i w) z - L S z| ≤ β) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ P).real {S |
      empiricalMean (L S) S + β + (2 * n * β + M) * √(Real.log (1 / δ) / (2 * n)) <
        ∫ z, L S z ∂P} ≤ δ := by
  have : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set Pn := Measure.pi fun _ : Fin n ↦ P
  have hd (i : Fin n) : Measurable fun S : Fin n → Z ↦ L S (S i) :=
    hL.comp (measurable_id.prodMk (measurable_pi_apply i))
  have hLS (S : Fin n → Z) : Integrable (L S) P :=
    .of_mem_Icc 0 M (hL.comp measurable_prodMk_left).aemeasurable (ae_of_all _ (hLM S))
  let gap (S : Fin n → Z) : ℝ := ∫ z, L S z ∂P - empiricalMean (L S) S
  have hgap : Measurable gap := by
    simp only [gap, empiricalMean_def]
    exact hL.stronglyMeasurable.integral_prod_right'.measurable.sub
      ((Finset.measurable_sum _ fun i _ ↦ hd i).div_const _)
  have hmean : ∫ S, gap S ∂Pn ≤ β := by
    rw [integral_integral_sub_empiricalMean_eq_averageStability hn.ne'
      (.of_mem_Icc 0 M hL.aemeasurable (ae_of_all _ fun q ↦ hLM q.1 q.2))
      fun i ↦ .of_mem_Icc 0 M (hd i).aemeasurable (ae_of_all _ fun S ↦ hLM S (S i))]
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
    exact (le_abs_self _).trans (abs_averageStability_le fun S i z ↦ hβ S i z z)
  have hbd (i : Fin n) (S T : Fin n → Z) (h : ∀ j, j ≠ i → S j = T j) :
      |gap S - gap T| ≤ (2 * n * β + M) / n := by
    rw [show S = update T i (S i) from eq_update_iff.2 ⟨rfl, h⟩]
    refine (abs_integral_sub_empiricalMean_update_sub_le (hLS T) (hLS _)
      (abs_sub_le_of_nonneg_of_le (hLM _ _).1 (hLM _ _).2 (hLM _ _).1 (hLM _ _).2)
      (hβ T i (S i))).trans_eq ?_
    field_simp
  refine (measureReal_mono fun S hS ↦ ?_).trans
    (Probability.measureReal_integral_add_mul_sqrt_lt_le_of_bounded_differences
      (fun _ : Fin n ↦ P) hgap hbd hδ)
  simp only [mem_ofPred_eq, gap] at hS hmean ⊢
  linarith

end TauCeti
