/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Statistics.Samples.EmpiricalMean
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.McDiarmid.Basic
import TauCeti.Probability.Moments.SubGamma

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
(Bousquet–Elisseeff; Mohri–Rostamizadeh–Talwalkar, Theorem 14.2). Two facts give this bound. The
expected gap is the average stability, the mean effect on the loss at a fresh point of putting that
point into the sample (Hardt–Recht, Proposition 7), hence at most `β`. And one training point
changes the gap by at most `2 β + M / n`, so that the bounded-differences inequality applies.

## Main results

* `TauCeti.integral_integral_sub_empiricalMean_eq_averageStability`: the expected generalization
  gap is the average stability.
* `TauCeti.abs_averageStability_le`: the average stability of a `β`-uniformly stable algorithm is
  at most `β` in absolute value.
* `TauCeti.abs_integral_sub_empiricalMean_update_sub_le`: the bounded differences of the gap.
* `TauCeti.stable_generalization`: the high-probability bound.

## References

* O. Bousquet, A. Elisseeff, *Stability and generalization*, J. Mach. Learn. Res. 2 (2002),
  499–526.
* M. Hardt, B. Recht, *Patterns, Predictions, and Actions*, Princeton University Press, 2022.
* M. Mohri, A. Rostamizadeh, A. Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT Press,
  2018, Section 14.

The proof of the high-probability bound is adapted from B. Braams, `lean-CKSD`
(<https://github.com/bjbraams/lean-CKSD>), `CKSD/Learning/Generalization/Stability.lean`.
-/

public section

open MeasureTheory Set Function
open scoped NNReal BigOperators

variable {Z : Type*} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P] {n : ℕ}
  {L : (Fin n → Z) → Z → ℝ} {M β : ℝ}

/-- Average stability (Hardt–Recht, Definition 9) is the expected decrease in loss at a fresh
point when it replaces a training point, averaged over the training indices. -/
noncomputable def MeasureTheory.Measure.averageStability (P : Measure Z)
    (L : (Fin n → Z) → Z → ℝ) : ℝ :=
  ∫ S, ∫ S', (∑ i, (L S (S' i) - L (update S i (S' i)) (S' i))) / n
    ∂(Measure.pi fun _ : Fin n ↦ P) ∂(Measure.pi fun _ : Fin n ↦ P)

theorem MeasureTheory.Measure.averageStability_def (P : Measure Z) (L : (Fin n → Z) → Z → ℝ) :
    P.averageStability L =
      ∫ S, ∫ S', (∑ i, (L S (S' i) - L (update S i (S' i)) (S' i))) / n
        ∂(Measure.pi fun _ : Fin n ↦ P) ∂(Measure.pi fun _ : Fin n ↦ P) := by rfl

namespace TauCeti

/-- **The expected generalization gap is the average stability.** For an i.i.d. sample `S` of size
`n ≠ 0` and an independent copy `S'` of it, the expected risk minus the expected empirical mean of
the loss is the expectation of the average over `i` of `L S (S' i) - L (update S i (S' i)) (S' i)`,
the decrease of the loss at `S' i` when the `i`-th training point is replaced by `S' i`.
This assumes integrability of the joint loss `(S, z) ↦ L S z` under the product law and of each
diagonal loss `S ↦ L S (S i)` under the sample law. -/
theorem integral_integral_sub_empiricalMean_eq_averageStability (hn : n ≠ 0)
    (hL : Integrable (uncurry L) ((Measure.pi fun _ : Fin n ↦ P).prod P))
    (hd : ∀ i, Integrable (fun S ↦ L S (S i)) (Measure.pi fun _ : Fin n ↦ P)) :
    ∫ S, (∫ z, L S z ∂P - empiricalMean (L S) S) ∂(Measure.pi fun _ : Fin n ↦ P) =
      P.averageStability L := by
  rw [Measure.averageStability_def]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  set Pn := Measure.pi fun _ : Fin n ↦ P
  -- the loss at a fresh point that has been put into the sample at the place `i`
  have hu (i : Fin n) : Integrable (fun q : (Fin n → Z) × Z ↦ L (update q.1 i q.2) q.2)
      (Pn.prod P) := by
    simpa [comp_def] using
      (measurePreserving_update_prod_pi (fun _ ↦ P) i).integrable_comp_of_integrable (hd i)
  have hdi (i : Fin n) : ∫ S, L S (S i) ∂Pn = ∫ S, ∫ w, L (update S i w) w ∂P ∂Pn := by
    simpa using (integral_integral_update_pi (fun _ ↦ P) i (hd i)).symm
  have hinner : ∀ᵐ S ∂Pn, ∫ S', (∑ i, (L S (S' i) - L (update S i (S' i)) (S' i))) / n ∂Pn =
      (∑ i, (∫ z, L S z ∂P - ∫ w, L (update S i w) w ∂P)) / n := by
    filter_upwards [hL.prod_right_ae, ae_all_iff.2 fun i ↦ (hu i).prod_right_ae] with S h1 h2
    have h1 : Integrable (L S) P := h1
    have h12 (i : Fin n) : Integrable (fun z ↦ L S z - L (update S i z) z) P := h1.sub (h2 i)
    rw [integral_div, integral_finsetSum _ fun i _ ↦
      integrable_comp_eval (μ := fun _ : Fin n ↦ P) (h12 i)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_comp_eval (μ := fun _ : Fin n ↦ P) (h12 i).aestronglyMeasurable,
      integral_sub h1 (h2 i)]
  have hLi : Integrable (fun S ↦ ∫ z, L S z ∂P) Pn := hL.integral_prod_left
  have hui (i : Fin n) : Integrable (fun S ↦ ∫ w, L (update S i w) w ∂P) Pn :=
    (hu i).integral_prod_left
  have hdiff (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun S ↦ ∫ z, L S z ∂P - ∫ w, L (update S i w) w ∂P) Pn := hLi.sub (hui i)
  simp only [empiricalMean_def]
  rw [integral_congr_ae hinner, integral_div,
    integral_sub hLi ((integrable_finsetSum _ fun i _ ↦ hd i).div_const _), integral_div,
    integral_finsetSum _ fun i _ ↦ hd i,
    integral_finsetSum _ hdiff]
  simp only [hdi, integral_sub hLi (hui _), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The average stability of a `β`-uniformly stable algorithm on samples of size `n ≠ 0` is at most
`β` in absolute value. -/
theorem abs_averageStability_le (hn : n ≠ 0) (hβ : ∀ S i w z, |L (update S i w) z - L S z| ≤ β) :
    |P.averageStability L| ≤ β := by
  rw [Measure.averageStability_def]
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hn)
  have hpt (S S' : Fin n → Z) :
      ‖(∑ i, (L S (S' i) - L (update S i (S' i)) (S' i))) / n‖ ≤ β := by
    have h := Fintype.expect_eq_sum_div_card fun i ↦ L S (S' i) - L (update S i (S' i)) (S' i)
    rw [Fintype.card_fin] at h
    rw [← h, Real.norm_eq_abs]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun i _ ↦ ?_)
    rw [abs_sub_comm]
    exact hβ S i _ _
  have hprob {f : (Fin n → Z) → ℝ} (hf : ∀ S, ‖f S‖ ≤ β) :
      ‖∫ S, f S ∂(Measure.pi fun _ : Fin n ↦ P)‖ ≤ β := by
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin n ↦ P) (ae_of_all _ hf)
  exact hprob fun S ↦ hprob (hpt S)

/-- **Bounded differences of the generalization gap.** If replacing the `i`-th training point by `w`
changes every loss by at most `β`, both loss sections are integrable, and the updated predictor's
losses at `w` and `S i` differ by at most `M`, then the replacement changes the gap by at most
`2 β + M / n`. -/
theorem abs_integral_sub_empiricalMean_update_sub_le {S : Fin n → Z} {i : Fin n} {w : Z}
    (hS : Integrable (L S) P) (hS' : Integrable (L (update S i w)) P)
    (hLM : |L (update S i w) w - L (update S i w) (S i)| ≤ M)
    (hβ : ∀ z, |L (update S i w) z - L S z| ≤ β) :
    |(∫ z, L (update S i w) z ∂P - empiricalMean (L (update S i w)) (update S i w)) -
      (∫ z, L S z ∂P - empiricalMean (L S) S)| ≤ 2 * β + M / n := by
  have hne : Nonempty (Fin n) := ⟨i⟩
  set T := update S i w
  have hrisk : |∫ z, L T z ∂P - ∫ z, L S z ∂P| ≤ β := by
    rw [← integral_sub hS' hS]
    simpa only [probReal_univ, mul_one, Real.norm_eq_abs] using
      norm_integral_le_of_norm_le_const (μ := P) (f := fun z ↦ L T z - L S z) (ae_of_all _ hβ)
  -- the empirical mean changes through the replaced point and through the predictor
  have hpoint : |empiricalMean (L T) T - empiricalMean (L T) S| ≤ M / n := by
    rw [empiricalMean_update_sub, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right hLM (Nat.cast_nonneg _)
  have hpred : |empiricalMean (L T) S - empiricalMean (L S) S| ≤ β := by
    rw [empiricalMean_eq_expect, empiricalMean_eq_expect, ← Finset.expect_sub_distrib]
    exact (Finset.abs_expect_le _ _).trans
      (Finset.expect_le Finset.univ_nonempty fun j _ ↦ hβ (S j))
  rw [abs_le] at hrisk hpoint hpred ⊢
  constructor <;> linarith

/-- **Generalization of uniformly stable algorithms.** Let `L S z` be jointly measurable with
values in `[0, M]`, assume replacing one point changes each loss by at most `β`, and let `S` be an
i.i.d. sample of size `n ≥ 1`. Then, for `δ > 0`, with probability at least `1 - δ` the risk is at
most the empirical mean of the loss plus `β + (2 n β + M) √(log (1 / δ) / (2 n))`. For `δ ≥ 1` the
statement is trivial. -/
theorem stable_generalization (hn : 0 < n)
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
    exact (le_abs_self _).trans (abs_averageStability_le hn.ne' hβ)
  have hsub := Probability.hasSubgaussianMGF_of_bounded_differences_fin (fun _ : Fin n ↦ P) gap
    hgap (2 * β + M / n) fun S i w ↦
      abs_integral_sub_empiricalMean_update_sub_le (hLS S) (hLS _)
        (abs_sub_le_of_nonneg_of_le (hLM _ _).1 (hLM _ _).2 (hLM _ _).1 (hLM _ _).2) (hβ S i w)
  obtain ⟨S₀⟩ := nonempty_of_isProbabilityMeasure Pn
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans (hβ S₀ ⟨0, hn⟩ (S₀ ⟨0, hn⟩) (S₀ ⟨0, hn⟩))
  have hM0 : 0 ≤ M := (hLM S₀ (S₀ ⟨0, hn⟩)).1.trans (hLM S₀ (S₀ ⟨0, hn⟩)).2
  set a := Real.log (1 / δ)
  -- the deviation is the quantile of the sub-Gaussian tail of the gap at the level `exp (-a) = δ`
  have hthr : √(2 * ((n * ((2 * β + M / n).toNNReal / 2) ^ 2 : ℝ≥0) : ℝ) * a) =
      (2 * n * β + M) * √(a / (2 * n)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * n * β + M), ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    push_cast
    rw [Real.coe_toNNReal _ (by positivity)]
    field_simp
  have htail := hsub.hasSubgammaMGF.measureReal_gt_sqrt_add_le a
  rw [NNReal.coe_zero, zero_mul, add_zero, hthr, Real.exp_neg, Real.exp_log (by positivity),
    one_div, inv_inv] at htail
  refine (measureReal_mono fun S hS ↦ ?_).trans htail
  simp only [mem_ofPred_eq, gap] at hS hmean ⊢
  linarith

end TauCeti
