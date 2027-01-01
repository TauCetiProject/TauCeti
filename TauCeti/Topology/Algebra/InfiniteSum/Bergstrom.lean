/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Bergström's inequality for series

Bergström's inequality, also known as the Cauchy–Schwarz inequality in Engel form, bounds
`(∑ i, f i) ^ 2 / ∑ i, g i` by `∑ i, f i ^ 2 / g i`. For finite sums it is
`Finset.sq_sum_div_le_sum_sq_div_of_nonneg`, in which the weights `g` are nonnegative and `f`
vanishes wherever `g` does. This file proves it for series. In `[0, ∞]` it holds for all `f` and
`g`. For real series it holds under the conditions of the finite case, with the sum on the right
taken in `[0, ∞]`. No summability is needed: if one of the two series on the left does not converge,
the left side is the junk value `0`.

If `f` vanishes wherever `g` does, the weights `g`, of any sign, are summable and the series of
`f i ^ 2 / g i` converges, then `f` is summable.

## Main results

* `ENNReal.sq_tsum_div_tsum_le_tsum`: Bergström's inequality for series in `[0, ∞]`.
* `ENNReal.ofReal_sq_tsum_div_tsum_le_tsum`: Bergström's inequality for real series.
* `Summable.of_sq_div`: if the weights `g`, of any sign, are summable, `f` vanishes wherever `g`
  does, and the series of `f i ^ 2 / g i` converges, then `f` is summable.
-/

public section

open Filter
open scoped ENNReal Topology

/-- **Bergström's inequality for series in `[0, ∞]`**: for all `f` and `g`, the square of the sum of
`f`, divided by the sum of `g`, is at most the sum of `f i ^ 2 / g i`. -/
theorem ENNReal.sq_tsum_div_tsum_le_tsum {ι : Type*} (f g : ι → ℝ≥0∞) :
    (∑' i, f i) ^ 2 / ∑' i, g i ≤ ∑' i, f i ^ 2 / g i := by
  by_cases hG : ∑' i, g i = ∞
  · simp [hG]
  by_cases hE : ∑' i, f i ^ 2 / g i = ∞
  · exact hE ▸ le_top
  -- Both series converge, so all terms are finite, and `f` vanishes wherever `g` does.
  have hg (i : ι) : g i ≠ ∞ := ne_top_of_tsum_ne_top hG i
  have he (i : ι) : f i ^ 2 / g i ≠ ∞ := ne_top_of_tsum_ne_top hE i
  have hfg (i : ι) : f i ^ 2 / g i * g i = f i ^ 2 := ENNReal.div_mul_cancel'
    (fun h0 => by_contra fun hf => he i (ENNReal.div_eq_top_iff.2 (.inl ⟨hf, h0⟩)))
    fun h => absurd h (hg i)
  have hf (i : ι) : f i ≠ ∞ := fun h =>
    ENNReal.mul_ne_top (he i) (hg i) (by rw [hfg i, h, ENNReal.top_pow two_ne_zero])
  -- The Cauchy–Schwarz inequality holds for finite sums, and passes to the limit.
  have hF : Tendsto (fun s : Finset ι => ∑ i ∈ s, f i) atTop (𝓝 (∑' i, f i)) :=
    CompleteLattice.summable.hasSum
  refine ENNReal.div_le_of_le_mul <|
    le_of_tendsto' (((ENNReal.continuous_pow 2).tendsto _).comp hF) fun s => ?_
  refine le_trans ?_ (mul_le_mul' (sum_le_tsum s) (sum_le_tsum s))
  have h := ENNReal.coe_le_coe.2 <| s.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (r := fun i => (f i).toNNReal) (f := fun i => (f i ^ 2 / g i).toNNReal)
    (g := fun i => (g i).toNNReal) (fun _ _ => zero_le) (fun _ _ => zero_le) fun i _ => by
      rw [← ENNReal.toNNReal_pow, ← ENNReal.toNNReal_mul, hfg i]
  push_cast at h
  simpa only [Function.comp_apply, ENNReal.coe_toNNReal, hf, hg, he, ne_eq,
    not_false_eq_true] using h

/-- **Bergström's inequality for real series.** Let the weights `g` be nonnegative, and let `f`
vanish wherever `g` does. Then the square of the sum of `f`, divided by the sum of `g`, is at most
the sum of `f i ^ 2 / g i` in `[0, ∞]`. This needs no summability: if one of the series on the left
does not converge, the left side is `0`. -/
theorem ENNReal.ofReal_sq_tsum_div_tsum_le_tsum {ι : Type*} {f g : ι → ℝ} (hg : ∀ i, 0 ≤ g i)
    (hfg : ∀ i, g i = 0 → f i = 0) :
    ENNReal.ofReal ((∑' i, f i) ^ 2 / ∑' i, g i) ≤ ∑' i, ENNReal.ofReal (f i ^ 2 / g i) := by
  rcases eq_or_ne (∑' i, g i) 0 with h0 | h0
  · simp [h0]
  have hsum : Summable g := by_contra fun h => h0 (tsum_eq_zero_of_not_summable h)
  have key {a b : ℝ} (hb : 0 < b) :
      ENNReal.ofReal (a ^ 2 / b) = ‖a‖ₑ ^ 2 / ENNReal.ofReal b := by
    rw [ENNReal.ofReal_div_of_pos hb, ← sq_abs a, ENNReal.ofReal_pow (abs_nonneg a),
      Real.eNorm_eq_ofReal_abs]
  calc ENNReal.ofReal ((∑' i, f i) ^ 2 / ∑' i, g i)
      = ‖∑' i, f i‖ₑ ^ 2 / ∑' i, ENNReal.ofReal (g i) := by
        rw [key ((tsum_nonneg hg).lt_of_ne' h0), ENNReal.ofReal_tsum_of_nonneg hg hsum]
    _ ≤ (∑' i, ‖f i‖ₑ) ^ 2 / ∑' i, ENNReal.ofReal (g i) := by
        gcongr
        exact eNorm_tsum_le_tsum_eNorm
    _ ≤ ∑' i, ‖f i‖ₑ ^ 2 / ENNReal.ofReal (g i) := ENNReal.sq_tsum_div_tsum_le_tsum _ _
    _ = ∑' i, ENNReal.ofReal (f i ^ 2 / g i) := tsum_congr fun i => by
        rcases (hg i).eq_or_lt with hi | hi
        · simp [← hi, hfg i hi.symm]
        · exact (key hi).symm

/-- Let the weights `g` be summable, of any sign, and let `f` vanish wherever `g` does. If the
series of `f i ^ 2 / g i` converges, then `f` is summable. -/
theorem Summable.of_sq_div {ι : Type*} {f g : ι → ℝ} (h : Summable fun i => f i ^ 2 / g i)
    (hsum : Summable g) (hfg : ∀ i, g i = 0 → f i = 0) : Summable f := by
  refine (h.abs.add hsum.abs).of_norm_bounded fun i => ?_
  rcases eq_or_ne (g i) 0 with hi | hi
  · simp [hi, hfg i hi]
  · have hg := abs_pos.2 hi
    rw [Real.norm_eq_abs, abs_div, abs_pow, div_add' _ _ _ hg.ne', le_div_iff₀ hg]
    nlinarith [sq_nonneg (|f i| - |g i|), mul_nonneg (abs_nonneg (f i)) hg.le]
