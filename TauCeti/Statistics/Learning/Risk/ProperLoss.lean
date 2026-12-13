/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Brier loss on a finite label space

For any real report, even outside the probability simplex, the excess expected Brier loss
is the sum of squared coordinate errors.

For logarithmic loss, see `TauCeti.neg_sum_mul_log_eq_neg_sum_mul_log_add_sum_mul_log_div`
and `TauCeti.neg_sum_mul_log_le_neg_sum_mul_log` in `TauCeti.Analysis.SpecialFunctions.Log.MulLog`.

## References

* L. Breiman, J. H. Friedman, R. A. Olshen and C. J. Stone, *Classification and Regression
  Trees*, Proposition 4.19 (mean-squared-error form of the Brier identity).
-/

public section

open Finset

namespace TauCeti

variable {ι : Type*} [Fintype ι] {p : ι → ℝ}

/-- The expected Brier loss of a report minus that of the true probabilities is its squared
Euclidean error. The report can be any real vector. -/
theorem sum_mul_sum_sub_ite_sq_sub_sum_mul_sum_sub_ite_sq_eq_sum_sub_sq
    [DecidableEq ι] (hp : ∑ i, p i = 1) (q : ι → ℝ) :
    (∑ j, p j * ∑ k, (q k - if k = j then 1 else 0) ^ 2) -
      (∑ j, p j * ∑ k, (p k - if k = j then 1 else 0) ^ 2) = ∑ k, (q k - p k) ^ 2 := by
  -- Isolate the contribution of the observed label to the squared loss.
  have loss (r : ι → ℝ) (j : ι) :
      (∑ k, (r k - if k = j then 1 else 0) ^ 2) = (∑ k, r k ^ 2) + (1 - 2 * r j) := by
    calc
      _ = ∑ k, (r k ^ 2 + if k = j then 1 - 2 * r k else 0) := by
        refine sum_congr rfl fun k _ ↦ ?_
        split <;> ring
      _ = _ := by simp [sum_add_distrib]
  simp_rw [loss, mul_add, sum_add_distrib, ← sum_mul, hp, one_mul]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun k _ ↦ by ring

end TauCeti
