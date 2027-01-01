/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Algebra.Order.BigOperators.Field

/-!
# Bergström's inequality for series

Bergström's inequality, also known as the Cauchy–Schwarz inequality in Engel form, bounds
`(∑ i, f i) ^ 2 / ∑ i, g i` by `∑ i, f i ^ 2 / g i`. For finite sums it is
`Finset.sq_sum_div_le_sum_sq_div_of_nonneg`, in which the weights `g` are nonnegative and `f`
vanishes wherever `g` does. This file proves it for real series under the same conditions, with the
sum on the right taken in `[0, ∞]`. No summability is needed: if one of the two series on the left
does not converge, the left side is the junk value `0`.

## Main results

* `ENNReal.ofReal_sq_tsum_div_tsum_le_tsum`: Bergström's inequality for series.
-/

public section

open Filter
open scoped ENNReal Topology

/-- **Bergström's inequality for series.** Let the weights `g` be nonnegative, and let `f` vanish
wherever `g` does. Then the square of the sum of `f`, divided by the sum of `g`, is at most the sum
of `f i ^ 2 / g i` in `[0, ∞]`. This needs no summability: if one of the series on the left does not
converge, the left side is `0`. -/
theorem ENNReal.ofReal_sq_tsum_div_tsum_le_tsum {ι : Type*} {f g : ι → ℝ} (hg : ∀ i, 0 ≤ g i)
    (hfg : ∀ i, g i = 0 → f i = 0) :
    ENNReal.ofReal ((∑' i, f i) ^ 2 / ∑' i, g i) ≤ ∑' i, ENNReal.ofReal (f i ^ 2 / g i) := by
  by_cases hf : Summable f
  swap
  · simp [tsum_eq_zero_of_not_summable hf]
  rcases eq_or_ne (∑' i, g i) 0 with h0 | h0
  · simp [h0]
  have hsum : Summable g := by_contra fun h => h0 (tsum_eq_zero_of_not_summable h)
  -- The inequality holds for finite sums, and passes to the limit.
  have hF : Tendsto (fun s : Finset ι => ∑ i ∈ s, f i) atTop (𝓝 (∑' i, f i)) := hf.hasSum
  have hG : Tendsto (fun s : Finset ι => ∑ i ∈ s, g i) atTop (𝓝 (∑' i, g i)) := hsum.hasSum
  refine le_of_tendsto' (ENNReal.tendsto_ofReal ((hF.pow 2).div hG h0)) fun s => ?_
  refine (ENNReal.ofReal_le_ofReal <| s.sq_sum_div_le_sum_sq_div_of_nonneg (fun i _ => hg i)
    fun i _ => hfg i).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => div_nonneg (sq_nonneg _) (hg i)]
  exact sum_le_tsum s
