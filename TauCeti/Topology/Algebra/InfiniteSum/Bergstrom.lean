/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.Analysis.Normed.Module.InfiniteSum

/-!
# Bergström's inequality for series

Bergström's inequality, also known as the Cauchy–Schwarz inequality in Engel form, bounds
`(∑ i, f i) ^ 2 / ∑ i, g i` by `∑ i, f i ^ 2 / g i`. For finite sums it is
`Finset.sq_sum_div_le_sum_sq_div_of_nonneg`, in which the weights `g` are nonnegative and `f`
vanishes wherever `g` does. This file proves it for series. In `[0, ∞]` it holds for all `f` and
`g`. It is derived from the weighted Cauchy–Schwarz inequality
`TauCeti.sq_tsum_le_tsum_inv_mul_tsum_mul_sq` with the weights `(g i)⁻¹`, which must be neither `0`
nor `∞` there; here `g i` may be `0` or `∞`. For real series the inequality holds under the
conditions of the finite case, with the sum on the right taken in `[0, ∞]`. No summability is
needed: if one of the two series on the left does not converge, the left side is the junk value `0`.

If `f` vanishes wherever `g` does, the weights `g`, of any sign, are summable and the series of
`f i ^ 2 / g i` converges, then `f` is summable. This is `Summable.smul_of_summable_norm_sq_mul` for
the weights `g` and the function `f / g`.

## Main results

* `ENNReal.sq_tsum_div_le_tsum_sq_div`: Bergström's inequality for series in `[0, ∞]`.
* `ENNReal.ofReal_sq_tsum_div_le_tsum_sq_div`: Bergström's inequality for real series.
* `Summable.of_sq_div`: if the weights `g`, of any sign, are summable, `f` vanishes wherever `g`
  does, and the series of `f i ^ 2 / g i` converges, then `f` is summable.
-/

public section

open Function
open scoped ENNReal

/-- **Bergström's inequality for series in `[0, ∞]`**: for all `f` and `g`, the square of the sum of
`f`, divided by the sum of `g`, is at most the sum of `f i ^ 2 / g i`. -/
theorem ENNReal.sq_tsum_div_le_tsum_sq_div {ι : Type*} (f g : ι → ℝ≥0∞) :
    (∑' i, f i) ^ 2 / ∑' i, g i ≤ ∑' i, f i ^ 2 / g i := by
  by_cases hG : ∑' i, g i = ∞
  · simp [hG]
  by_cases hE : ∑' i, f i ^ 2 / g i = ∞
  · exact hE ▸ le_top
  -- Both series converge, so every `g i` is finite, and `f` vanishes wherever `g` does.
  have hfg : support f ⊆ support g := fun i hf hg =>
    ne_top_of_tsum_ne_top hE i (ENNReal.div_eq_top_iff.2 (.inl ⟨pow_ne_zero 2 hf, hg⟩))
  -- On the support of `g`, the weights `(g i)⁻¹` are neither `0` nor `∞`.
  have h := TauCeti.sq_tsum_le_tsum_inv_mul_tsum_mul_sq (fun i : support g => f i)
    (fun i => (g i)⁻¹) (fun i => ENNReal.inv_ne_zero.2 (ne_top_of_tsum_ne_top hG i))
    fun i => ENNReal.inv_ne_top.2 i.property
  simp only [inv_inv, tsum_subtype_eq_of_support_subset hfg, tsum_subtype_support] at h
  refine ENNReal.div_le_of_le_mul' (h.trans ?_)
  simp only [div_eq_mul_inv, mul_comm (f _ ^ 2)]
  gcongr
  exact tsum_comp_le_tsum_of_injective Subtype.val_injective fun i => (g i)⁻¹ * f i ^ 2

/-- **Bergström's inequality for real series.** Let the weights `g` be nonnegative, and let `f`
vanish wherever `g` does. Then the square of the sum of `f`, divided by the sum of `g`, is at most
the sum of `f i ^ 2 / g i` in `[0, ∞]`. This needs no summability: if one of the series on the left
does not converge, the left side is `0`. -/
theorem ENNReal.ofReal_sq_tsum_div_le_tsum_sq_div {ι : Type*} {f g : ι → ℝ} (hg : ∀ i, 0 ≤ g i)
    (hfg : ∀ i, g i = 0 → f i = 0) :
    ENNReal.ofReal ((∑' i, f i) ^ 2 / ∑' i, g i) ≤ ∑' i, ENNReal.ofReal (f i ^ 2 / g i) := by
  rcases eq_or_ne (∑' i, g i) 0 with h0 | h0
  · simp [h0]
  have hsum : Summable g := by_contra fun h => h0 (tsum_eq_zero_of_not_summable h)
  have key {a b : ℝ} (hb : 0 < b) :
      ENNReal.ofReal (a ^ 2 / b) = ‖a‖ₑ ^ 2 / ENNReal.ofReal b := by
    rw [ENNReal.ofReal_div_of_pos hb, Real.enorm_sq_eq_ofReal_sq]
  calc ENNReal.ofReal ((∑' i, f i) ^ 2 / ∑' i, g i)
      = ‖∑' i, f i‖ₑ ^ 2 / ∑' i, ENNReal.ofReal (g i) := by
        rw [key ((tsum_nonneg hg).lt_of_ne' h0), ENNReal.ofReal_tsum_of_nonneg hg hsum]
    _ ≤ (∑' i, ‖f i‖ₑ) ^ 2 / ∑' i, ENNReal.ofReal (g i) := by
        gcongr
        exact eNorm_tsum_le_tsum_eNorm
    _ ≤ ∑' i, ‖f i‖ₑ ^ 2 / ENNReal.ofReal (g i) := ENNReal.sq_tsum_div_le_tsum_sq_div _ _
    _ = ∑' i, ENNReal.ofReal (f i ^ 2 / g i) := tsum_congr fun i => by
        rcases (hg i).eq_or_lt with hi | hi
        · simp [← hi, hfg i hi.symm]
        · exact (key hi).symm

/-- Let the weights `g` be summable, of any sign, and let `f` vanish wherever `g` does. If the
series of `f i ^ 2 / g i` converges, then `f` is summable. -/
theorem Summable.of_sq_div {ι : Type*} {f g : ι → ℝ} (h : Summable fun i => f i ^ 2 / g i)
    (hsum : Summable g) (hfg : ∀ i, g i = 0 → f i = 0) : Summable f := by
  refine (hsum.smul_of_summable_norm_sq_mul (h := fun i => f i / g i) ?_).congr fun i =>
    mul_div_cancel_of_imp' (hfg i)
  refine h.congr fun i => ?_
  rcases eq_or_ne (g i) 0 with hi | hi
  · simp [hi]
  · rw [Real.norm_eq_abs, sq_abs]
    field_simp
