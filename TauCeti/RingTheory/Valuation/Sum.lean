/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Basic

/-!
# Weighted ultrametric bounds on finite sums

Mathlib's `Valuation.map_sum_le` bounds the value of a finite sum by a common bound on the values
of its terms. This file records the weighted form: if every term satisfies `v (f i) * c ≤ B`, then
so does the sum, and `Valuation.map_sub_mul_le` is the corresponding weighted form of
`Valuation.map_sub_le` for a difference. Weighted bounds of this shape arise when estimating the
terms of polynomial expressions against a varying scale, as in
`TauCeti/RingTheory/Valuation/Polynomial/Weighted.lean`.

## Main results

* `Valuation.map_sum_mul_le`: the ultrametric bound on a finite sum, with every term weighted by a
  common factor.
* `Valuation.map_sub_mul_le`: the ultrametric bound on a difference, with both terms weighted by a
  common factor.
* `Valuation.map_le_map_sum_of_distinct_val`: if the terms of nonzero value of a finite sum have
  pairwise distinct values, each term has value at most that of the sum.
-/

public section

namespace Valuation

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀)

/-- The ultrametric bound on a finite sum, with every term weighted by a common factor `c`. -/
theorem map_sum_mul_le {ι : Type*} {s : Finset ι} {f : ι → R} {c B : Γ₀}
    (h : ∀ i ∈ s, v (f i) * c ≤ B) : v (∑ i ∈ s, f i) * c ≤ B :=
  Finset.sum_induction f (fun x ↦ v x * c ≤ B) (fun x y hx hy ↦
    (mul_le_mul_left (v.map_add x y) c).trans ((max_mul ..).trans_le (max_le hx hy))) (by simp) h

/-- The ultrametric bound on a difference, with both terms weighted by a common factor `c`. -/
theorem map_sub_mul_le {x y : R} {c B : Γ₀} (hx : v x * c ≤ B) (hy : v y * c ≤ B) :
    v (x - y) * c ≤ B :=
  (mul_le_mul_left (v.map_sub x y) c).trans ((max_mul ..).trans_le (max_le hx hy))

/-- If the terms of nonzero value of a finite sum have pairwise distinct values, each term has
value at most that of the sum: the term of largest value is unique, so it carries the value of the
sum. -/
theorem map_le_map_sum_of_distinct_val {ι : Type*} {s : Finset ι} {f : ι → R}
    (hdistinct : ∀ i ∈ s, ∀ j ∈ s, v (f i) ≠ 0 → v (f i) = v (f j) → i = j)
    {i : ι} (hi : i ∈ s) : v (f i) ≤ v (∑ j ∈ s, f j) := by
  classical
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s (fun i ↦ v (f i)) ⟨i, hi⟩
  rcases eq_or_ne (v (f j)) 0 with h0 | h0
  · exact (hmax i hi).trans (h0 ▸ zero_le)
  refine (hmax i hi).trans (v.map_sum_eq_of_lt hj fun k hk ↦ ?_).ge
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hk
  exact lt_of_le_of_ne (hmax k hk.1) fun hkj ↦
    hk.2 (hdistinct k hk.1 j hj (hkj.trans_ne h0) hkj)

end Valuation

end
