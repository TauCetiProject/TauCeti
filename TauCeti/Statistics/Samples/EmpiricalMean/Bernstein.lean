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
`Measure.pi fun _ ↦ P`, the centred terms `± (g - ∫ g dP) / n` of the empirical mean of an
a.e. strongly measurable `g` with values in `[0, b]` satisfy Bernstein's condition with second
moment at most `b m / n²` for
any `m ≥ ∫ g dP` (`MeasureTheory.Measure.hasSubgammaMGF_sub_integral` and
`TauCeti.HasSubgammaMGF.const_mul`). Their sums over the draws are sub-gamma
(`TauCeti.HasSubgammaMGF.sum_pi`). The quantile bound gives Bernstein's inequality for the
empirical mean: it deviates from `∫ g dP` by more than
`√(2 b m log(2/δ) / n) + b log(2/δ) / (3 n)` with probability at most `δ`.

## Main results

* `MeasureTheory.Measure.measureReal_lt_abs_empiricalMean_sub_le`: Bernstein's inequality
  for the empirical mean of an a.e. measurable function with values in `[0, b]`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, §2.4 and §2.8.
-/

public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

namespace TauCeti

variable {Z : Type*} [MeasurableSpace Z] (P : Measure Z) {g : Z → ℝ} {b : ℝ} {n : ℕ}

/-- **Bernstein's inequality for an empirical mean of a bounded function.** If `g` is a.e. strongly
measurable, `0 ≤ g ≤ b` a.e. and `∫ g dP ≤ m` for a probability law `P`, then for `n ≥ 1` draws
independently sampled from `P`
and every `δ > 0`, the empirical mean of `g` deviates from `∫ g dP` by more than
`√(2 b m log(2/δ) / n) + b log(2/δ) / (3 n)` with probability at most `δ`. -/
theorem _root_.MeasureTheory.Measure.measureReal_lt_abs_empiricalMean_sub_le
    [IsProbabilityMeasure P] [NeZero n] (hgm : AEStronglyMeasurable g P)
    (hg : ∀ᵐ u ∂P, g u ∈ Icc 0 b) {m : ℝ} (hm : ∫ u, g u ∂P ≤ m) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ P).real {z |
      √(2 * b * m * Real.log (2 / δ) / n) + b * Real.log (2 / δ) / (3 * n) <
        |empiricalMean g z - ∫ u, g u ∂P|} ≤ δ := by
  set ℓ := Real.log (2 / δ)
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  set μg := ∫ u, g u ∂P
  have hb : 0 ≤ b := by obtain ⟨u, hu⟩ := hg.exists; exact hu.1.trans hu.2
  have hm0 : 0 ≤ m := (integral_nonneg_of_ae (hg.mono fun _ hu ↦ hu.1)).trans hm
  obtain ⟨hY, hY'⟩ := P.hasSubgammaMGF_sub_integral hgm hg hm
  have hsum (z : Fin n → Z) : ∑ i, (g (z i) - μg) / n = empiricalMean g z - μg := by
    rw [← Finset.sum_div, empiricalMean_eq_finiteMean, ← finiteMean_sub_const, Function.comp_def,
      finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul, inv_mul_eq_div]
  have hsum' (z : Fin n → Z) : ∑ i, (μg - g (z i)) / n = -(empiricalMean g z - μg) := by
    rw [← hsum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  set r := (n : ℝ≥0)⁻¹
  set t := √(2 * ((n * (r ^ 2 * (b * m).toNNReal) : ℝ≥0) : ℝ) * ℓ) +
    ((r * (b.toNNReal / 3) : ℝ≥0) : ℝ) * ℓ with ht
  have hs : t = √(2 * b * m * ℓ / n) + b * ℓ / (3 * n) := by
    rw [ht]
    unfold r
    push_cast
    rw [Real.coe_toNNReal _ (mul_nonneg hb hm0), Real.coe_toNNReal _ hb]
    exact congrArg₂ (· + ·) (congrArg Real.sqrt (by field_simp)) (by field_simp)
  calc _ ≤ (Measure.pi fun _ : Fin n ↦ P).real
        ({z | t < ∑ i, (g (z i) - μg) / n} ∪ {z | t < ∑ i, (μg - g (z i)) / n}) := by
        refine measureReal_mono fun z hz ↦ ?_
        simp only [mem_union, mem_ofPred_eq, hsum, hsum']
        exact lt_abs.1 (by rwa [hs])
    _ ≤ exp (-ℓ) + exp (-ℓ) := by
        refine (measureReal_union_le _ _).trans ?_
        simpa only [t, Fintype.card_fin, r, NNReal.coe_inv, NNReal.coe_natCast,
          inv_mul_eq_div] using
          add_le_add
            (((hY.const_mul r).sum_pi (ι := Fin n)).measureReal_gt_sqrt_add_le ℓ)
            (((hY'.const_mul r).sum_pi (ι := Fin n)).measureReal_gt_sqrt_add_le ℓ)
    _ = δ := by rw [Real.exp_neg, Real.exp_log (div_pos two_pos hδ), inv_div]; ring

end TauCeti
