/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Samples.EmpiricalMean
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Average stability and the expected generalization gap

A learning algorithm trained on an i.i.d. sample `S : ι → Z` of a law `P` produces a predictor
whose loss at a point `z` is `L S z`. Its risk is `∫ L S z ∂P`, and its empirical risk is the
average `(∑ i, L S (S i)) / n` of the losses at the sample points, with `n = Fintype.card ι`.
This file compares the two in expectation over the sample, through the *replace-one sample*
`update S i z`, in which the `i`-th point is replaced by an independent copy `z` of it.

The replace-one identity: the pair `(update S i z, S i)` has the same law as `(S, z)`
(`TauCeti.measurePreserving_update_eval_swap`), so the risk of the predictor trained on `S` has
the same expectation as its loss at the point `S i`, for the predictor trained on `update S i z`,
which never saw that point. Averaging over `i`:

* `MeasureTheory.Measure.integral_sub_eq_integral_integral_sum_update`: the expected
  generalization gap is the *average stability*, the expectation of
  `n⁻¹ ∑ i, (L S z - L (update S i z) z)`, which compares the loss at a fresh point `z` of the
  predictor that did not see it with that of the predictor trained on `update S i z`, which did.
  This is Hardt and Recht's Prop. 7 and Shalev-Shwartz and Ben-David's Thm. 13.2.
* `MeasureTheory.Measure.averageStability` (with `MeasureTheory.Measure.averageStability_def`)
  uses an independent sample, one fresh point per index.
  `TauCeti.integral_integral_sub_sum_div_card_eq_averageStability` identifies it with the expected
  gap, `TauCeti.integral_integral_sub_empiricalMean_eq_averageStability` states this with
  `TauCeti.empiricalMean` for samples `Fin n → Z`, and `TauCeti.abs_averageStability_le` bounds it
  using only losses at the replacing points.
* `MeasureTheory.Measure.lintegral_lintegral_le_lintegral_add_of_update_le`: if replacing one
  sample point raises the loss at the replaced point by at most `β`, then the expected risk is at
  most the expected empirical risk plus `β`. It is stated for losses valued in `ℝ≥0∞`, so it
  needs only measurability, not integrability.

Combined with a uniform stability bound for a learning rule, such as regularized empirical risk
minimization over a reproducing-kernel Hilbert space, the last statement bounds its expected
risk by its expected empirical risk plus the stability constant `β`. With the minimality of the
rule and the unbiasedness of the empirical risk of a fixed comparison predictor
(`TauCeti.lintegral_sum_comp_eval_div_card`), this gives oracle inequalities in expectation.

## References

* M. Hardt and B. Recht, *Patterns, Predictions, and Actions: Foundations of Machine Learning*,
  Princeton University Press, 2022, Chapter 6: Def. 9 and Prop. 7.
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning*, Cambridge University
  Press, 2014, Thm. 13.2.
-/

public section

open MeasureTheory Function
open scoped ENNReal

namespace MeasureTheory.Measure

variable {Z : Type*} [MeasurableSpace Z] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Uniform stability bounds the expected generalization gap.** For a loss `L S z` of the
predictor trained on the sample `S`, measurable in `(S, z)`, if replacing the `i`-th sample point
by `z` raises the loss at the replaced point `S i` by at most `β`, then the expected risk is at
most the expected empirical risk plus `β`, for an i.i.d. sample of a probability law `P`. -/
theorem lintegral_lintegral_le_lintegral_add_of_update_le [Nonempty ι] (P : Measure Z)
    [IsProbabilityMeasure P] {L : (ι → Z) → Z → ℝ≥0∞} (hL : Measurable (uncurry L))
    {β : ℝ≥0∞} (hβ : ∀ S i z, L (update S i z) (S i) ≤ L S (S i) + β) :
    ∫⁻ S, ∫⁻ z, L S z ∂P ∂Measure.pi (fun _ ↦ P) ≤
      ∫⁻ S, (∑ i, L S (S i)) / Fintype.card ι ∂Measure.pi (fun _ ↦ P) + β := by
  set π := Measure.pi fun _ : ι ↦ P
  have hn : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by simp
  have hn' : (Fintype.card ι : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hdiag (i : ι) : Measurable fun S : ι → Z ↦ L S (S i) :=
    hL.comp (measurable_id.prodMk (measurable_pi_apply i))
  -- For each `i`, the fresh-point loss `L S z` has the law of `L (update S i z) (S i)`.
  have hi (i : ι) : ∫⁻ S, ∫⁻ z, L S z ∂P ∂π ≤ ∫⁻ S, L S (S i) ∂π + β := by
    rw [← TauCeti.lintegral_lintegral_update_eval_swap (fun _ ↦ P) i hL]
    calc ∫⁻ S, ∫⁻ z, L (update S i z) (S i) ∂P ∂π ≤ ∫⁻ S, ∫⁻ _ : Z, (L S (S i) + β) ∂P ∂π :=
          lintegral_mono fun S ↦ lintegral_mono fun z ↦ hβ S i z
      _ = ∫⁻ S, L S (S i) ∂π + β := by
          simp only [lintegral_const, measure_univ, mul_one]
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  -- Average the bounds over `i`.
  calc ∫⁻ S, ∫⁻ z, L S z ∂P ∂π = (∑ _ : ι, ∫⁻ S, ∫⁻ z, L S z ∂P ∂π) / Fintype.card ι := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm,
          ENNReal.mul_div_cancel_right hn hn']
    _ ≤ (∑ i : ι, (∫⁻ S, L S (S i) ∂π + β)) / Fintype.card ι := by
        gcongr with i
        exact hi i
    _ = ∫⁻ S, (∑ i, L S (S i)) / Fintype.card ι ∂π + β := by
        rw [Finset.sum_add_distrib, ENNReal.div_add_div_same.symm, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_comm, ENNReal.mul_div_cancel_right hn hn',
          ← lintegral_finsetSum _ fun i _ ↦ hdiag i]
        simp_rw [ENNReal.div_eq_inv_mul]
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ ↦ hdiag i)]

/-- **The expected generalization gap is the average stability** (Hardt–Recht, Prop. 7). For a
real loss `L S z` of the predictor trained on the sample `S`, integrable in `(S, z)` and at the
sample points, the expected difference between the risk and the empirical risk is the expectation
over the sample `S` and an independent point `z` of
`n⁻¹ ∑ i, (L S z - L (update S i z) z)`: the loss at `z` of the predictor that did not see `z`,
minus that of the predictor trained with `z` in place of the `i`-th point. -/
theorem integral_sub_eq_integral_integral_sum_update [Nonempty ι] (P : Measure Z)
    [IsProbabilityMeasure P] {L : (ι → Z) → Z → ℝ}
    (hL : Integrable (uncurry L) ((Measure.pi fun _ ↦ P).prod P))
    (hdiag : ∀ i, Integrable (fun S ↦ L S (S i)) (Measure.pi fun _ ↦ P)) :
    ∫ S, (∫ z, L S z ∂P - (∑ i, L S (S i)) / Fintype.card ι) ∂Measure.pi (fun _ ↦ P) =
      ∫ S, ∫ z, (∑ i, (L S z - L (update S i z) z)) / Fintype.card ι ∂P
        ∂Measure.pi (fun _ ↦ P) := by
  set π := Measure.pi fun _ : ι ↦ P
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by simp
  -- The loss of the predictor trained on the replace-one sample, at the replacing point.
  have hupd (i : ι) : Integrable (fun q : (ι → Z) × Z ↦ L (update q.1 i q.2) q.2) (π.prod P) := by
    simpa only [update_self] using TauCeti.integrable_comp_update_prod (fun _ ↦ P) i (hdiag i)
  have heq (i : ι) : ∫ S, ∫ z, L (update S i z) z ∂P ∂π = ∫ S, L S (S i) ∂π := by
    simpa only [update_self] using TauCeti.integral_integral_update_pi (fun _ ↦ P) i (hdiag i)
  have hrisk : Integrable (fun S ↦ ∫ z, L S z ∂P) π := hL.integral_prod_left
  have hsum : Integrable (fun S ↦ (∑ i, L S (S i)) / Fintype.card ι) π :=
    (integrable_finsetSum _ fun i _ ↦ hdiag i).div_const _
  have hsub (i : ι) : Integrable (fun q : (ι → Z) × Z ↦ L q.1 q.2 - L (update q.1 i q.2) q.2)
      (π.prod P) := hL.sub (hupd i)
  have hF : Integrable (fun q : (ι → Z) × Z ↦
      (∑ i, (L q.1 q.2 - L (update q.1 i q.2) q.2)) / Fintype.card ι) (π.prod P) :=
    (integrable_finsetSum _ fun i _ ↦ hsub i).div_const _
  rw [← integral_prod _ hF, integral_div, integral_finsetSum _ fun i _ ↦ hsub i,
    integral_sub hrisk hsum, integral_div, integral_finsetSum _ fun i _ ↦ hdiag i]
  have hsplit (i : ι) : ∫ q, (L q.1 q.2 - L (update q.1 i q.2) q.2) ∂π.prod P =
      ∫ S, ∫ z, L S z ∂P ∂π - ∫ S, L S (S i) ∂π := by
    rw [integral_sub (f := fun q ↦ L q.1 q.2) hL (hupd i), ← heq i,
      integral_prod (fun q ↦ L q.1 q.2) hL, integral_prod _ (hupd i)]
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_div,
    mul_div_cancel_left₀ _ hn]

end MeasureTheory.Measure

variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Z]

/-- Average stability (Hardt–Recht, Definition 9) is the expected decrease in loss at a fresh
point when it replaces a training point, averaged over the training indices. -/
noncomputable def MeasureTheory.Measure.averageStability (P : Measure Z)
    (L : (ι → Z) → Z → ℝ) : ℝ :=
  ∫ S, ∫ S', (∑ i, (L S (S' i) - L (update S i (S' i)) (S' i))) / Fintype.card ι
    ∂(Measure.pi fun _ : ι ↦ P) ∂(Measure.pi fun _ : ι ↦ P)

/-- The defining formula of the average stability. -/
theorem MeasureTheory.Measure.averageStability_def (P : Measure Z) (L : (ι → Z) → Z → ℝ) :
    P.averageStability L =
      ∫ S, ∫ S', (∑ i, (L S (S' i) - L (update S i (S' i)) (S' i))) / Fintype.card ι
        ∂(Measure.pi fun _ : ι ↦ P) ∂(Measure.pi fun _ : ι ↦ P) := by rfl

namespace TauCeti

variable {P : Measure Z} [IsProbabilityMeasure P] {L : (ι → Z) → Z → ℝ}

/-- **The expected generalization gap is the average stability.** For a nonempty i.i.d. sample
`S` and an independent copy `S'`, the expected gap equals the expected average over `i` of
`L S (S' i) - L (update S i (S' i)) (S' i)`, the decrease in loss at `S' i` when it replaces `S i`.
This assumes integrability of the joint loss `(S, z) ↦ L S z` under the product law and of each
diagonal loss `S ↦ L S (S i)` under the sample law. -/
theorem integral_integral_sub_sum_div_card_eq_averageStability [Nonempty ι]
    (hL : Integrable (uncurry L) ((Measure.pi fun _ : ι ↦ P).prod P))
    (hd : ∀ i, Integrable (fun S ↦ L S (S i)) (Measure.pi fun _ : ι ↦ P)) :
    ∫ S, (∫ z, L S z ∂P - (∑ i, L S (S i)) / Fintype.card ι)
      ∂(Measure.pi fun _ : ι ↦ P) = P.averageStability L := by
  rw [P.integral_sub_eq_integral_integral_sum_update hL hd, Measure.averageStability_def]
  -- Each coordinate of the independent sample has law P.
  set Pn := Measure.pi fun _ : ι ↦ P
  have hu (i : ι) : Integrable (fun q : (ι → Z) × Z ↦ L (update q.1 i q.2) q.2)
      (Pn.prod P) := by
    simpa only [update_self] using integrable_comp_update_prod (fun _ ↦ P) i (hd i)
  apply integral_congr_ae
  filter_upwards [hL.prod_right_ae, ae_all_iff.2 fun i ↦ (hu i).prod_right_ae] with S h1 h2
  have h1 : Integrable (L S) P := h1
  have h12 (i : ι) : Integrable (fun z ↦ L S z - L (update S i z) z) P := h1.sub (h2 i)
  rw [integral_div, integral_div, integral_finsetSum _ fun i _ ↦ h12 i,
    integral_finsetSum _ fun i _ ↦ integrable_comp_eval (μ := fun _ : ι ↦ P) (h12 i)]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦
    (integral_comp_eval (μ := fun _ : ι ↦ P) (h12 i).aestronglyMeasurable).symm

/-- If replacing a training point changes the loss at the replacing point by at most `β`,
then the absolute average stability on nonempty samples is at most `β`. -/
theorem abs_averageStability_le [Nonempty ι] {β : ℝ}
    (hβ : ∀ S i z, |L (update S i z) z - L S z| ≤ β) :
    |P.averageStability L| ≤ β := by
  rw [Measure.averageStability_def]
  have hpt (S S' : ι → Z) :
      ‖(∑ i, (L S (S' i) - L (update S i (S' i)) (S' i))) / Fintype.card ι‖ ≤ β := by
    have h := Fintype.expect_eq_sum_div_card fun i ↦ L S (S' i) - L (update S i (S' i)) (S' i)
    rw [← h, Real.norm_eq_abs]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun i _ ↦ ?_)
    rw [abs_sub_comm]
    exact hβ S i _
  have hprob {f : (ι → Z) → ℝ} (hf : ∀ S, ‖f S‖ ≤ β) :
      ‖∫ S, f S ∂(Measure.pi fun _ : ι ↦ P)‖ ≤ β := by
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : ι ↦ P) (ae_of_all _ hf)
  exact hprob fun S ↦ hprob (hpt S)

/-- The expected gap identity for the empirical mean of a sample indexed by `Fin n`,
assuming integrability of the joint loss and each diagonal loss. -/
theorem integral_integral_sub_empiricalMean_eq_averageStability {n : ℕ}
    {L : (Fin n → Z) → Z → ℝ} (hn : n ≠ 0)
    (hL : Integrable (uncurry L) ((Measure.pi fun _ : Fin n ↦ P).prod P))
    (hd : ∀ i, Integrable (fun S ↦ L S (S i)) (Measure.pi fun _ : Fin n ↦ P)) :
    ∫ S, (∫ z, L S z ∂P - empiricalMean (L S) S) ∂(Measure.pi fun _ : Fin n ↦ P) =
      P.averageStability L := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hn)
  simpa only [empiricalMean_def, Fintype.card_fin] using
    integral_integral_sub_sum_div_card_eq_averageStability hL hd

end TauCeti
