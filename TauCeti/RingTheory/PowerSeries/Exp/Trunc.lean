/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.Algebra.Algebra.Rat

import TauCeti.RingTheory.PowerSeries.Exp.Derivative

/-!
# Taylor polynomials of the exponential

Truncating the rescaled formal exponential gives the polynomial Taylor approximation to
`exp (z X)`. Its derivative minus `z` times the polynomial is a single monomial, the
first coefficient lost when differentiating the truncated series.
-/

public section

open scoped Polynomial Nat
open Finset

namespace PowerSeries

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Evaluation of the Taylor polynomial of `exp (z X)` as a finite exponential sum. -/
theorem eval_trunc_rescale_exp (z t : A) (q : ℕ) :
    (trunc q (rescale z (exp A))).eval t =
      ∑ i ∈ range q, algebraMap ℚ A (1 / i !) * (z * t) ^ i := by
  rw [← Polynomial.eval₂_id, eval₂_trunc_eq_sum_range]
  simp only [RingHom.id_apply, coeff_rescale, coeff_exp, mul_pow]
  exact sum_congr rfl fun i _ ↦ by ring

/-- The Taylor polynomial of `exp (z X)` with positive truncation length has constant term `1`. -/
@[simp]
theorem eval_zero_trunc_rescale_exp (z : A) (n : ℕ) :
    (trunc (n + 1) (rescale z (exp A))).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_trunc]
  simp [coeff_rescale, coeff_exp]

/-- The residual of the Taylor polynomial of truncation length `n + 1` in the differential
equation `P' = z P` is the monomial `-z^(n+1) X^n / n!`. -/
theorem derivative_sub_C_mul_trunc_rescale_exp (z : A) (n : ℕ) :
    (trunc (n + 1) (rescale z (exp A))).derivative -
        Polynomial.C z * trunc (n + 1) (rescale z (exp A)) =
      -Polynomial.monomial n (z ^ (n + 1) * algebraMap ℚ A (1 / n !)) := by
  rw [← trunc_derivative, derivative_rescale_exp, trunc_C_mul, trunc_succ]
  simp only [mul_add, sub_add_cancel_left, Polynomial.C_mul_monomial, coeff_rescale, coeff_exp,
    pow_succ]
  congr 2
  ring

/-- Evaluation of the residual of the Taylor polynomial in the equation `P' = z P`. -/
theorem eval_derivative_sub_mul_trunc_rescale_exp (z t : A) (n : ℕ) :
    (trunc (n + 1) (rescale z (exp A))).derivative.eval t -
        z * (trunc (n + 1) (rescale z (exp A))).eval t =
      -(z ^ (n + 1) * algebraMap ℚ A (1 / n !)) * t ^ n := by
  simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_neg, Polynomial.eval_monomial, neg_mul]
    using congrArg (Polynomial.eval t) (derivative_sub_C_mul_trunc_rescale_exp z n)

section OrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The Taylor polynomial of positive truncation length is at least `1` at a point with
nonnegative rescaled argument. -/
theorem one_le_eval_trunc_rescale_exp {z t : K} (h : 0 ≤ z * t) (n : ℕ) :
    1 ≤ (trunc (n + 1) (rescale z (exp K))).eval t := by
  rw [eval_trunc_rescale_exp, sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, map_one, mul_one]
  apply le_add_of_nonneg_left
  refine sum_nonneg fun i _ ↦ ?_
  simp only [one_div, map_inv₀, map_natCast]
  positivity

/-- At any point with absolute value at most `1`, the absolute residual of the Taylor
polynomial in `P' = z P` is at most `|z|^(n+1)`. -/
theorem abs_eval_derivative_sub_mul_trunc_rescale_exp_le (z : K) {t : K} (ht : |t| ≤ 1) (n : ℕ) :
    |(trunc (n + 1) (rescale z (exp K))).derivative.eval t -
        z * (trunc (n + 1) (rescale z (exp K))).eval t| ≤ |z| ^ (n + 1) := by
  rw [eval_derivative_sub_mul_trunc_rescale_exp]
  simp only [one_div, map_inv₀, map_natCast, abs_mul, abs_neg, abs_pow, abs_inv,
    abs_of_nonneg (Nat.cast_nonneg n.factorial : (0 : K) ≤ n.factorial)]
  refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg t) ht)).trans ?_
  simpa only [div_eq_mul_inv] using
    div_le_self (by positivity : (0 : K) ≤ |z| ^ (n + 1))
      (by exact_mod_cast Nat.factorial_pos n : (1 : K) ≤ n.factorial)

end OrderedField

end PowerSeries
