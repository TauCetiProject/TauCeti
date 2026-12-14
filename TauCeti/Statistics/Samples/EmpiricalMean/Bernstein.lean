/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.SubGamma
public import TauCeti.Statistics.Samples.EmpiricalMean

/-!
# Bernstein's inequality for empirical means

For `n` independent draws `z` from a probability law `P`, given by the product measure
`Measure.pi fun _ ↦ P`, the centred terms `± (g - ∫ g dP) / n` of the empirical mean of a function
`g` with values in `[0, b]` satisfy Bernstein's condition with second moment at most `b m / n²` for
any `m ≥ ∫ g dP` (`TauCeti.hasSubgammaMGF_sub_integral_div`), and their sums over the draws are
sub-gamma (`TauCeti.HasSubgammaMGF.sum_pi`). The quantile form of the sub-gamma tail bound then
gives Bernstein's inequality for the empirical mean: it deviates from `∫ g dP` by more than
`√(2 b m log(2/δ) / n) + 2 b log(2/δ) / (3 n)` with probability at most `δ`.

## Main results

* `TauCeti.measureReal_lt_abs_empiricalMean_sub_le`: Bernstein's inequality for the empirical
  mean of a function with values in `[0, b]`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, §2.4 and §2.8.
-/

public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

namespace TauCeti

variable {Z : Type*} [MeasurableSpace Z] (P : Measure Z) {g : Z → ℝ} {b : ℝ} {n : ℕ}

/-- **Bernstein's inequality for an empirical mean of a bounded function.** If `0 ≤ g ≤ b` almost
everywhere and `∫ g dP ≤ m` for a probability law `P`, then for `n ≥ 1` independent draws from `P`
and every `δ > 0`, the empirical mean of `g` deviates from `∫ g dP` by more than
`√(2 b m log(2/δ) / n) + 2 b log(2/δ) / (3 n)` with probability at most `δ`. -/
theorem measureReal_lt_abs_empiricalMean_sub_le [IsProbabilityMeasure P] [NeZero n]
    (hgm : AEStronglyMeasurable g P) (hg : ∀ᵐ u ∂P, g u ∈ Icc 0 b) {m : ℝ}
    (hm : ∫ u, g u ∂P ≤ m) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ P).real {z |
      √(2 * b * m * Real.log (2 / δ) / n) + 2 * b * Real.log (2 / δ) / (3 * n) <
        |empiricalMean g z - ∫ u, g u ∂P|} ≤ δ := by
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact measureReal_le_one.trans hδ1
  set ℓ := Real.log (2 / δ)
  have hℓ : 0 ≤ ℓ := (Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)).le
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  set μg := ∫ u, g u ∂P
  have hb : 0 ≤ b := by obtain ⟨u, hu⟩ := hg.exists; exact hu.1.trans hu.2
  have hm0 : 0 ≤ m := (integral_nonneg_of_ae (hg.mono fun _ hu ↦ hu.1)).trans hm
  obtain ⟨hY, hY'⟩ := hasSubgammaMGF_sub_integral_div P hgm hg hm hn
  have hsum (z : Fin n → Z) : ∑ i, (g (z i) - μg) / n = empiricalMean g z - μg := by
    rw [empiricalMean_def, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hsum' (z : Fin n → Z) : ∑ i, (μg - g (z i)) / n = -(empiricalMean g z - μg) := by
    rw [← hsum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  -- The threshold of the sub-gamma tail bound is at most the stated one.
  set t := √(2 * ((n * (b * m / n ^ 2).toNNReal : ℝ≥0) : ℝ) * ℓ) +
    (((b / n).toNNReal / 3 : ℝ≥0) : ℝ) * ℓ with ht
  have hs : t ≤ √(2 * b * m * ℓ / n) + 2 * b * ℓ / (3 * n) := by
    rw [ht, NNReal.coe_mul, NNReal.coe_div, Real.coe_toNNReal _ (div_nonneg (mul_nonneg hb hm0)
      (sq_nonneg _)), Real.coe_toNNReal _ (div_nonneg hb hn.le)]
    push_cast
    refine add_le_add (le_of_eq (congrArg _ (by field_simp))) ?_
    rw [show b / n / 3 * ℓ = b * ℓ / (3 * n) by field_simp]
    gcongr
    nlinarith [mul_nonneg hb hℓ]
  calc _ ≤ (Measure.pi fun _ : Fin n ↦ P).real
        ({z | t < ∑ i, (g (z i) - μg) / n} ∪ {z | t < ∑ i, (μg - g (z i)) / n}) := by
        refine measureReal_mono fun z hz ↦ ?_
        simp only [mem_union, mem_ofPred_eq, hsum, hsum']
        exact lt_abs.1 (hs.trans_lt hz)
    _ ≤ exp (-ℓ) + exp (-ℓ) := by
        refine (measureReal_union_le _ _).trans ?_
        simpa only [Fintype.card_fin] using add_le_add
          ((hY.sum_pi (ι := Fin n)).measureReal_gt_sqrt_add_le ℓ)
          ((hY'.sum_pi (ι := Fin n)).measureReal_gt_sqrt_add_le ℓ)
    _ = δ := by rw [Real.exp_neg, Real.exp_log (div_pos two_pos hδ), inv_div]; ring

end TauCeti
