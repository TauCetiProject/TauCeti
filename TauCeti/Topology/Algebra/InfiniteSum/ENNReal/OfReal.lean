/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Real families with a finite sum of positive parts

For a real family `g : α → ℝ`, the sum `∑' x, ENNReal.ofReal (g x)` in `ℝ≥0∞` is the sum of the
positive parts of the entries. When it is finite, `g` is bounded above by it, and only finitely
many entries of `g` exceed any given positive threshold. The entries may be negative, and the
family need not be summable in `ℝ`.

For a nonnegative sequence, a bound on this sum is the same as a bound on all the partial sums in
`ℝ`, so either form can be used to say that the total is at most a given constant.

## Main results

* `ENNReal.bddAbove_range_of_tsum_ofReal_ne_top`: the family is bounded above.
* `ENNReal.finite_setOf_lt_of_tsum_ofReal_ne_top`: its strict superlevel sets at positive
  thresholds are finite.
* `ENNReal.tsum_ofReal_le_ofReal_iff_sum_range_le`: for a nonnegative sequence, the sum is at most
  `c` exactly when every partial sum is (`ENNReal.tsum_ofReal_le_one_iff_sum_range_le_one` is the
  case `c = 1`).
* `Set.Finite.finsum_mem_eq_toReal_tsum_ofReal_sub`: a finite sum of reals is the difference of the
  sums of its positive and negative parts computed in `ℝ≥0∞`.
-/

public section

open scoped ENNReal

namespace ENNReal

variable {α : Type*} {g : α → ℝ}

/-- A real family whose positive parts have finite sum is bounded above. -/
theorem bddAbove_range_of_tsum_ofReal_ne_top (h : ∑' x, ENNReal.ofReal (g x) ≠ ∞) :
    BddAbove (Set.range g) :=
  ⟨(∑' x, ENNReal.ofReal (g x)).toReal, by
    rintro _ ⟨x, rfl⟩
    exact (ofReal_le_iff_le_toReal h).1 (le_tsum (fun y ↦ ENNReal.ofReal (g y)) x)⟩

/-- If the positive parts of a real family have finite sum, then only finitely many entries exceed
a positive threshold. -/
theorem finite_setOf_lt_of_tsum_ofReal_ne_top (h : ∑' x, ENNReal.ofReal (g x) ≠ ∞) {t : ℝ}
    (ht : 0 < t) : {x | t < g x}.Finite :=
  (finite_const_le_of_tsum_ne_top h (ofReal_pos.2 ht).ne').subset
    fun _ hx ↦ ofReal_le_ofReal (le_of_lt hx)

/-- For a nonnegative real sequence and `0 ≤ c`, the sum computed in `ℝ≥0∞` is at most `c` exactly
when every partial sum is at most `c`. -/
theorem tsum_ofReal_le_ofReal_iff_sum_range_le {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) {c : ℝ}
    (hc : 0 ≤ c) :
    ∑' i, ENNReal.ofReal (u i) ≤ ENNReal.ofReal c ↔ ∀ n, ∑ i ∈ Finset.range n, u i ≤ c := by
  simp_rw [ENNReal.tsum_eq_iSup_nat, iSup_le_iff, ← ofReal_sum_of_nonneg fun i _ ↦ hu i,
    ofReal_le_ofReal_iff hc]

/-- For a nonnegative real sequence, the sum computed in `ℝ≥0∞` is at most one exactly when every
partial sum is at most one. -/
theorem tsum_ofReal_le_one_iff_sum_range_le_one {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) :
    ∑' i, ENNReal.ofReal (u i) ≤ 1 ↔ ∀ n, ∑ i ∈ Finset.range n, u i ≤ 1 := by
  simpa only [ofReal_one] using tsum_ofReal_le_ofReal_iff_sum_range_le hu zero_le_one

end ENNReal

/-- A sum of reals over a finite set is the difference of the real parts of the sums of its positive
and negative parts in `ℝ≥0∞`. -/
theorem Set.Finite.finsum_mem_eq_toReal_tsum_ofReal_sub {α : Type*} {T : Set α} (hT : T.Finite)
    (g : α → ℝ) :
    ∑ᶠ x ∈ T, g x = (∑' x : T, ENNReal.ofReal (g x)).toReal -
      (∑' x : T, ENNReal.ofReal (-g x)).toReal := by
  have := hT.fintype
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, tsum_fintype, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', max_zero_sub_max_neg_zero_eq_self]
