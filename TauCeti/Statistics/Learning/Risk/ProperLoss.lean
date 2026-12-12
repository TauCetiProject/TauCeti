/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.MeanInequalities.LogSum
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Proper losses on a finite label space

When the true label probabilities are `p`, the excess expected logarithmic loss of reporting
`q` is the relative entropy of `p` with respect to `q`. The support condition ensures that a
label of positive probability is always assigned finite loss. The log-sum inequality
`TauCeti.sum_mul_log_div_le_of_nonneg` then gives optimality of the truthful report.

For the Brier loss, the excess expected loss is the sum of squared coordinate errors
for any real report, even outside the probability simplex.

## References

* L. Breiman, J. H. Friedman, R. A. Olshen and C. J. Stone, *Classification and Regression
  Trees*, Proposition 4.19 (mean-squared-error form of the Brier identity).
-/

public section

open Finset Real

namespace TauCeti

variable {ι : Type*} [Fintype ι] {p q : ι → ℝ}

/-- Cross entropy equals entropy plus the finite relative-entropy sum whenever the report is
nonzero on the support of the weights. The identity does not require normalization. -/
theorem neg_sum_mul_log_eq_neg_sum_mul_log_add_sum_mul_log_div
    (hsupp : ∀ i, q i = 0 → p i = 0) :
    -(∑ i, p i * log (q i)) =
      -(∑ i, p i * log (p i)) + ∑ i, p i * log (p i / q i) := by
  simp_rw [mul_log_div_of_zero_imp _ _ (hsupp _), sum_sub_distrib]
  abel

/-- Reporting the true nonnegative weights minimizes logarithmic loss among nonnegative reports
of at most the same total mass that are positive on the support of the truth. -/
theorem neg_sum_mul_log_le_neg_sum_mul_log (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hmass : ∑ i, q i ≤ ∑ i, p i) (hsupp : ∀ i, q i = 0 → p i = 0) :
    -(∑ i, p i * log (p i)) ≤ -(∑ i, p i * log (q i)) := by
  rw [neg_sum_mul_log_eq_neg_sum_mul_log_add_sum_mul_log_div hsupp, le_add_iff_nonneg_right]
  have h := sum_mul_log_div_le_of_nonneg (s := univ) (fun i _ ↦ hp i) (fun i _ ↦ hq i)
    (fun i _ ↦ hsupp i)
  refine le_trans (mul_nonneg (sum_nonneg fun i _ ↦ hp i) ?_) h
  rcases (sum_nonneg (s := univ) fun i _ ↦ hq i).eq_or_lt with hQ | hQ
  · simp [← hQ]
  · exact log_nonneg ((one_le_div hQ).2 hmass)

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
