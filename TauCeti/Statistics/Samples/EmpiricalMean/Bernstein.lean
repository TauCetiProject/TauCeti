/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.SubGamma
public import TauCeti.Statistics.Samples.EmpiricalMean
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Bernstein's inequality for empirical means

For `n` independent draws `z` from a probability law `P`, given by the product measure
`Measure.pi fun _ ↦ P`, the sum `∑ᵢ Y (z i)` of a variable `Y` that is sub-gamma under `P` is
sub-gamma, with `n` times the variance factor and the same scale. Applied to the centred terms
`± (g - ∫ g dP) / n` of the empirical mean of a function `g` with values in `[0, b]`, which satisfy
Bernstein's condition with second moment at most `b m / n²` for any `m ≥ ∫ g dP`, the quantile
form of the sub-gamma tail bound gives Bernstein's inequality for the empirical mean: it deviates
from `∫ g dP` by more than `√(2 b m log(2/δ) / n) + 2 b log(2/δ) / (3 n)` with probability at most
`δ`.

## Main results

* `TauCeti.HasSubgammaMGF.sum_pi`: the sum over `n` independent draws of a sub-gamma variable is
  sub-gamma.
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

variable {Z : Type*} [MeasurableSpace Z] {P : Measure Z}

/-- For `n` independent draws `z` from a probability law `P`, the sum `∑ᵢ Y (z i)` of a variable
`Y` that is sub-gamma under `P` with variance factor `v` and scale `c` is sub-gamma under
`Measure.pi fun _ ↦ P` with variance factor `n v` and scale `c`. -/
theorem HasSubgammaMGF.sum_pi [IsProbabilityMeasure P] {Y : Z → ℝ} {v c : ℝ≥0}
    (h : HasSubgammaMGF Y v c P) (n : ℕ) :
    HasSubgammaMGF (fun z : Fin n → Z ↦ ∑ i, Y (z i)) (n * v) c (Measure.pi fun _ ↦ P) := by
  have hi (i : Fin n) :
      HasSubgammaMGF (fun z : Fin n → Z ↦ Y (z i)) v c (Measure.pi fun _ ↦ P) :=
    ⟨fun t ht hct ↦ integrable_comp_eval (μ := fun _ : Fin n ↦ P) (i := i)
      (f := fun y ↦ exp (t * Y y)) (h.integrable_exp_mul ht hct),
      fun t ht hct ↦ by
        rw [mgf]
        exact (integral_comp_eval (μ := fun _ : Fin n ↦ P) (i := i) (f := fun y ↦ exp (t * Y y))
          (h.integrable_exp_mul ht hct).aestronglyMeasurable).trans_le (h.mgf_le ht hct)⟩
  simpa using HasSubgammaMGF.sum_of_iIndepFun
    (iIndepFun_pi (μ := fun _ : Fin n ↦ P) (X := fun _ ↦ Y) fun _ ↦ h.aemeasurable)
    (s := Finset.univ) (fun i _ ↦ hi i) (fun _ _ ↦ le_rfl)

variable (P) {g : Z → ℝ} {b : ℝ} {n : ℕ}

/-- **Bernstein's condition for a bounded function.** If `0 ≤ g ≤ b` almost everywhere and
`∫ g dP ≤ m` for a probability law `P`, then for every `s > 0` the centred variables
`(g - ∫ g dP) / s` and `(∫ g dP - g) / s` are sub-gamma with variance factor `b m / s²` and scale
`b / (3 s)`. -/
theorem hasSubgammaMGF_sub_integral_div [IsProbabilityMeasure P] (hgm : AEStronglyMeasurable g P)
    (hg : ∀ᵐ u ∂P, g u ∈ Icc 0 b) {m : ℝ} (hm : ∫ u, g u ∂P ≤ m) {s : ℝ} (hs : 0 < s) :
    HasSubgammaMGF (fun u ↦ (g u - ∫ u, g u ∂P) / s) (b * m / s ^ 2).toNNReal
        ((b / s).toNNReal / 3) P ∧
      HasSubgammaMGF (fun u ↦ (∫ u, g u ∂P - g u) / s) (b * m / s ^ 2).toNNReal
        ((b / s).toNNReal / 3) P := by
  set μg := ∫ u, g u ∂P
  have hb : 0 ≤ b := by obtain ⟨u, hu⟩ := hg.exists; exact hu.1.trans hu.2
  have hμ0 : 0 ≤ μg := integral_nonneg_of_ae (hg.mono fun _ hu ↦ hu.1)
  have hL2 : MemLp g 2 P := MemLp.of_bound hgm b (hg.mono fun u hu ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg hu.1]; exact hu.2)
  have hgint : Integrable g P := hL2.integrable one_le_two
  have hμb : μg ≤ b := (integral_mono_ae hgint (integrable_const b) (hg.mono fun _ hu ↦ hu.2)).trans
    (by simp)
  have hbs : ((b / s).toNNReal : ℝ) = b / s := Real.coe_toNNReal _ (div_nonneg hb hs.le)
  -- The second moment: `∫ (g - ∫ g)² = Var g ≤ ∫ g² ≤ b ∫ g ≤ b m`.
  have hvar : ∫ u, ((g u - μg) / s) ^ 2 ∂P ≤ (b * m / s ^ 2).toNNReal := by
    have h : ∫ u, (g u - μg) ^ 2 ∂P ≤ b * m := by
      rw [← variance_eq_integral hgm.aemeasurable]
      calc variance g P ≤ P[g ^ 2] := variance_le_expectation_sq hgm
        _ ≤ ∫ u, b * g u ∂P := integral_mono_ae (f := g ^ 2) hL2.integrable_sq
            (hgint.const_mul b) (by
            filter_upwards [hg] with u hu
            simp only [Pi.pow_apply]
            nlinarith [hu.1, hu.2])
        _ = b * μg := integral_const_mul b g
        _ ≤ b * m := mul_le_mul_of_nonneg_left hm hb
    simp only [div_pow, integral_div]
    exact (div_le_div_of_nonneg_right h (sq_nonneg s)).trans (Real.le_coe_toNNReal _)
  have hX : MemLp (fun u ↦ (g u - μg) / s) 2 P := by
    simpa only [div_eq_mul_inv, Pi.sub_apply] using (hL2.sub (memLp_const μg)).mul_const s⁻¹
  have hX' : MemLp (fun u ↦ (μg - g u) / s) 2 P := by
    simpa only [div_eq_mul_inv, Pi.sub_apply] using ((memLp_const μg).sub hL2).mul_const s⁻¹
  constructor
  · refine hX.hasSubgammaMGF_of_ae_le ?_
      (hg.mono fun u hu ↦ ?_) hvar
    · rw [integral_div, integral_sub hgint (integrable_const _)]
      simp [μg]
    · rw [hbs]
      exact div_le_div_of_nonneg_right (by linarith [hu.2]) hs.le
  · refine hX'.hasSubgammaMGF_of_ae_le ?_
      (hg.mono fun u hu ↦ ?_) ?_
    · rw [integral_div, integral_sub (integrable_const _) hgint]
      simp [μg]
    · rw [hbs]
      exact div_le_div_of_nonneg_right (by linarith [hu.1]) hs.le
    · simpa only [← neg_sub (g _) μg, neg_div, neg_sq] using hvar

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
  -- The sub-gamma threshold is at most the stated one.
  have hs : √(2 * ((n * (b * m / n ^ 2).toNNReal : ℝ≥0) : ℝ) * ℓ) +
      (((b / n).toNNReal / 3 : ℝ≥0) : ℝ) * ℓ ≤
      √(2 * b * m * ℓ / n) + 2 * b * ℓ / (3 * n) := by
    rw [NNReal.coe_mul, NNReal.coe_div, Real.coe_toNNReal _ (div_nonneg (mul_nonneg hb hm0)
      (sq_nonneg _)), Real.coe_toNNReal _ (div_nonneg hb hn.le)]
    push_cast
    refine add_le_add (le_of_eq (congrArg _ (by field_simp))) ?_
    rw [show b / n / 3 * ℓ = b * ℓ / (3 * n) by field_simp]
    gcongr
    nlinarith [mul_nonneg hb hℓ]
  calc _ ≤ (Measure.pi fun _ : Fin n ↦ P).real
        ({z | √(2 * ((n * (b * m / n ^ 2).toNNReal : ℝ≥0) : ℝ) * ℓ) +
          (((b / n).toNNReal / 3 : ℝ≥0) : ℝ) * ℓ < ∑ i, (g (z i) - μg) / n} ∪
        {z | √(2 * ((n * (b * m / n ^ 2).toNNReal : ℝ≥0) : ℝ) * ℓ) +
          (((b / n).toNNReal / 3 : ℝ≥0) : ℝ) * ℓ < ∑ i, (μg - g (z i)) / n}) := by
        refine measureReal_mono fun z hz ↦ ?_
        simp only [mem_union, mem_ofPred_eq, hsum, hsum']
        exact lt_abs.1 (hs.trans_lt hz)
    _ ≤ exp (-ℓ) + exp (-ℓ) :=
        (measureReal_union_le _ _).trans (add_le_add ((hY.sum_pi n).measureReal_gt_sqrt_add_le ℓ)
          ((hY'.sum_pi n).measureReal_gt_sqrt_add_le ℓ))
    _ = δ := by rw [Real.exp_neg, Real.exp_log (div_pos two_pos hδ), inv_div]; ring

end TauCeti
