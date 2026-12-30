/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Laguerre.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Polynomial.Laguerre.Recurrence

/-!
# The sign of Laguerre polynomials at large arguments

Let `aₙ = (-1) ^ n Lₙ^{(α)}(x)`. If `α > -1` and `x ≥ 4 n + 2 α - 2`, then `aₙ > 0`; for `n ≥ 1`
this says that the zeros of `Lₙ^{(α)}` in an ordered field lie below `4 n + 2 α - 2`. For `α ≥ -1`,
consecutive values are compared by `(n + α + 1) aₙ ≤ (n + 1) aₙ₊₁` if `x ≥ 4 n + 2 α + 2`, and by
`(n + 1) aₙ₊₁ ≤ (x - 2 n - α - 1) aₙ` if `x ≥ 4 n + 2 α - 2`. Everything follows from the three-term
recurrence, so the statements hold over linearly ordered commutative `ℚ`-algebras.

## Main results

* `Polynomial.neg_one_pow_mul_eval_laguerre_pos`: `0 < aₙ`.
* `Polynomial.mul_neg_one_pow_mul_eval_laguerre_le_succ`: `(n + α + 1) aₙ ≤ (n + 1) aₙ₊₁`.
* `Polynomial.succ_mul_neg_one_pow_mul_eval_laguerre_succ_le`:
  `(n + 1) aₙ₊₁ ≤ (x - 2 n - α - 1) aₙ`.

## References

* DLMF, *NIST Digital Library of Mathematical Functions*, <https://dlmf.nist.gov>, §18.9(i) for the
  recurrence and §18.16(iv) for the zeros.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The three-term recurrence for `aₙ = (-1) ^ n Lₙ^{(α)}(x)`. -/
private theorem add_two_mul_neg_one_pow_mul_eval_laguerre (α x : R) (n : ℕ) :
    (n + 2) * ((-1) ^ (n + 2) * (laguerre α (n + 2)).eval x) =
      (x - 2 * n - α - 3) * ((-1) ^ (n + 1) * (laguerre α (n + 1)).eval x) -
        (n + α + 1) * ((-1) ^ n * (laguerre α n).eval x) := by
  have h := congrArg (eval x) (laguerre_succ_succ α n)
  simp only [nsmul_eq_mul, eval_mul, eval_natCast, eval_sub, eval_C, eval_X, Nat.cast_add,
    Nat.cast_ofNat, eval_add, eval_ofNat] at h
  linear_combination (-1) ^ n * h

variable [LinearOrder R] [IsStrictOrderedRing R] {α x : R}

private theorem neg_one_pow_mul_eval_laguerre_nonneg_and_le (hα : -1 ≤ α) (n : ℕ)
    (hx : 4 * n + 2 * α + 2 ≤ x) :
    0 ≤ (-1) ^ n * (laguerre α n).eval x ∧
      (n + α + 1) * ((-1) ^ n * (laguerre α n).eval x) ≤
        (n + 1) * ((-1) ^ (n + 1) * (laguerre α (n + 1)).eval x) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_add] at hx
    simp only [pow_zero, laguerre_zero, eval_one, mul_one, zero_le_one, Nat.cast_zero, zero_add,
      pow_one, laguerre_one, eval_sub, eval_C, eval_X, true_and]
    linarith
  | succ n ih =>
    push_cast at hx ⊢
    obtain ⟨h0, h1⟩ := ih (by linarith)
    have h2 : 0 ≤ (-1) ^ (n + 1) * (laguerre α (n + 1)).eval x :=
      nonneg_of_mul_nonneg_right ((mul_nonneg (by linarith) h0).trans h1) (by linarith)
    refine ⟨h2, ?_⟩
    have h3 := mul_nonneg (sub_nonneg.2 hx) h2
    linarith [add_two_mul_neg_one_pow_mul_eval_laguerre α x n]

/-- For `α ≥ -1` and `x ≥ 4 n + 2 α + 2`, the numbers `aₙ = (-1) ^ n Lₙ^{(α)}(x)` satisfy
`(n + α + 1) aₙ ≤ (n + 1) aₙ₊₁`. -/
theorem mul_neg_one_pow_mul_eval_laguerre_le_succ (hα : -1 ≤ α) (n : ℕ)
    (hx : 4 * n + 2 * α + 2 ≤ x) :
    (n + α + 1) * ((-1) ^ n * (laguerre α n).eval x) ≤
      (n + 1) * ((-1) ^ (n + 1) * (laguerre α (n + 1)).eval x) :=
  (neg_one_pow_mul_eval_laguerre_nonneg_and_le hα n hx).2

/-- For `α > -1` and `x ≥ 4 n + 2 α - 2`, the value `Lₙ^{(α)}(x)` is nonzero and has the sign of
`(-1) ^ n`. -/
theorem neg_one_pow_mul_eval_laguerre_pos (hα : -1 < α) (n : ℕ) (hx : 4 * n + 2 * α ≤ x + 2) :
    0 < (-1) ^ n * (laguerre α n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hx
    have h := mul_neg_one_pow_mul_eval_laguerre_le_succ hα.le n (by linarith)
    exact pos_of_mul_pos_right ((mul_pos (by linarith) (ih (by linarith))).trans_le h)
      (by linarith)

/-- For `α ≥ -1` and `x ≥ 4 n + 2 α - 2`, the numbers `aₙ = (-1) ^ n Lₙ^{(α)}(x)` satisfy
`(n + 1) aₙ₊₁ ≤ (x - 2 n - α - 1) aₙ`. -/
theorem succ_mul_neg_one_pow_mul_eval_laguerre_succ_le (hα : -1 ≤ α) (n : ℕ)
    (hx : 4 * n + 2 * α ≤ x + 2) :
    (n + 1) * ((-1) ^ (n + 1) * (laguerre α (n + 1)).eval x) ≤
      (x - 2 * n - α - 1) * ((-1) ^ n * (laguerre α n).eval x) := by
  rcases n with - | n
  · simp
  · push_cast at hx ⊢
    have h := (neg_one_pow_mul_eval_laguerre_nonneg_and_le hα n (by linarith)).1
    linarith [add_two_mul_neg_one_pow_mul_eval_laguerre α x n,
      mul_nonneg (by linarith : 0 ≤ (n : R) + α + 1) h]

end Polynomial
