/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Algebra.Algebra.Rat

import TauCeti.Data.Nat.Factorial.Field
import TauCeti.RingTheory.PowerSeries.Exp.Derivative
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Taylor polynomials of the exponential

Over a `ℚ`-algebra, the coefficient of `xʲ` in the truncation of length `n + 1` is `1 / j!`
for `j ≤ n` and zero otherwise (`PowerSeries.coeff_trunc_exp`). If the algebra is nontrivial,
the polynomial has degree `n` (`PowerSeries.natDegree_trunc_exp`).

Truncating the rescaled formal exponential gives the polynomial Taylor approximation to
`exp (z X)`. Its derivative minus `z` times the polynomial is a single monomial, the
first coefficient lost when differentiating the truncated series. The rescaled exponential is
congruent to its Taylor polynomial of truncation length `n` modulo `X ^ n`, and the second-order
case is written out. Over a field of characteristic zero the unrescaled Taylor polynomial takes
the value `∑_{i < q} t ^ i / i!` (`TauCeti.eval_trunc_exp`).
-/

public section

open scoped Polynomial Nat
open Finset PowerSeries

namespace PowerSeries

open Polynomial

/-- The coefficients of the truncated exponential `1 + x + ⋯ + xⁿ / n!`: the coefficient of `xʲ`
is `1 / j!` for `j ≤ n` and `0` for `j > n`. -/
theorem coeff_trunc_exp {A : Type*} [Ring A] [Algebra ℚ A] (n j : ℕ) :
    (trunc (n + 1) (exp A)).coeff j = if j ≤ n then algebraMap ℚ A (1 / j !) else 0 := by
  simp [coeff_trunc, coeff_exp]

/-- Over a nontrivial `ℚ`-algebra, the truncated exponential `1 + x + ⋯ + xⁿ / n!` has degree
`n`. -/
@[simp]
theorem natDegree_trunc_exp {A : Type*} [Ring A] [Algebra ℚ A] [Nontrivial A] (n : ℕ) :
    (trunc (n + 1) (exp A)).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero
    (Nat.le_of_lt_succ (natDegree_trunc_lt (exp A) n)) ?_
  rw [coeff_trunc_exp, ite_eq_left le_rfl, _root_.map_ne_zero]
  exact one_div_ne_zero (Nat.cast_ne_zero.2 n.factorial_ne_zero)

end PowerSeries

namespace TauCeti

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Evaluation of the Taylor polynomial of `exp (z X)` as a finite exponential sum. -/
theorem eval_trunc_rescale_exp (z t : A) (q : ℕ) :
    (trunc q (rescale z (exp A))).eval t =
      ∑ i ∈ range q, algebraMap ℚ A (1 / i !) * (z * t) ^ i := by
  rw [← Polynomial.eval₂_id, eval₂_trunc_eq_sum_range]
  simp only [RingHom.id_apply, coeff_rescale, coeff_exp, mul_pow]
  exact sum_congr rfl fun i _ ↦ by ring

/-- Evaluation of the Taylor polynomial of `exp X` over a field of characteristic zero:
`∑_{i < q} t ^ i / i!`. -/
theorem eval_trunc_exp {K : Type*} [Field K] [CharZero K] (t : K) (q : ℕ) :
    (trunc q (exp K)).eval t = ∑ i ∈ range q, t ^ i / (i ! : K) := by
  simpa [div_eq_inv_mul] using eval_trunc_rescale_exp 1 t q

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
theorem eval_derivative_sub_mul_eval_trunc_rescale_exp (z t : A) (n : ℕ) :
    (trunc (n + 1) (rescale z (exp A))).derivative.eval t -
        z * (trunc (n + 1) (rescale z (exp A))).eval t =
      -(z ^ (n + 1) * algebraMap ℚ A (1 / n !)) * t ^ n := by
  simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_neg, Polynomial.eval_monomial, neg_mul]
    using congrArg (Polynomial.eval t) (derivative_sub_C_mul_trunc_rescale_exp z n)

/-- **The Taylor expansion of `exp (z X)` modulo `X ^ n`**: the rescaled exponential is congruent
to `∑_{i < n} (z ^ i / i!) X ^ i` modulo `X ^ n`. -/
theorem X_pow_dvd_rescale_exp_sub_sum (z : A) (n : ℕ) :
    (X : A⟦X⟧) ^ n ∣ rescale z (exp A) -
      ∑ i ∈ range n, C (algebraMap ℚ A (1 / i !) * z ^ i) * X ^ i := by
  have h : (trunc n (rescale z (exp A)) : A⟦X⟧) =
      ∑ i ∈ range n, C (algebraMap ℚ A (1 / i !) * z ^ i) * X ^ i := by
    ext m
    simp only [Polynomial.coeff_coe, coeff_trunc, coeff_rescale, coeff_exp, map_sum,
      coeff_C_mul_X_pow, sum_ite_eq, mem_range, mul_comm (z ^ m)]
  exact h ▸ X_pow_dvd_sub_trunc n _

/-- The second-order expansion `exp (z X) ≡ 1 + z X + (z² / 2) X²` modulo `X³`. -/
theorem X_pow_three_dvd_rescale_exp_sub (z : A) :
    (X : A⟦X⟧) ^ 3 ∣ rescale z (exp A) -
      (1 + C z * X + C (algebraMap ℚ A (1 / 2) * z ^ 2) * X ^ 2) := by
  simpa [sum_range_succ] using X_pow_dvd_rescale_exp_sub_sum z 3

/-- The second-order expansion `exp X ≡ 1 + X + (1 / 2) X²` modulo `X³`. -/
theorem X_pow_three_dvd_exp_sub :
    (X : A⟦X⟧) ^ 3 ∣ exp A - (1 + X + C (algebraMap ℚ A (1 / 2)) * X ^ 2) := by
  simpa using X_pow_three_dvd_rescale_exp_sub (1 : A)

section Ordered

variable [LinearOrder A] [IsStrictOrderedRing A]

/-- The Taylor polynomial of positive truncation length is at least `1` at a point with
nonnegative rescaled argument. -/
theorem one_le_eval_trunc_rescale_exp {z t : A} (h : 0 ≤ z * t) (n : ℕ) :
    1 ≤ (trunc (n + 1) (rescale z (exp A))).eval t := by
  rw [eval_trunc_rescale_exp, sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, map_one, mul_one]
  apply le_add_of_nonneg_left
  exact sum_nonneg fun i _ ↦
    mul_nonneg (Nat.algebraMap_one_div_factorial_mem_Icc (K := ℚ) (i + 1)).1 (pow_nonneg h _)

/-- At any point with absolute value at most `1`, the absolute residual of the Taylor
polynomial in `P' = z P` is at most `|z|^(n+1)`. -/
theorem abs_eval_derivative_sub_mul_eval_trunc_rescale_exp_le
    (z : A) {t : A} (ht : |t| ≤ 1) (n : ℕ) :
    |(trunc (n + 1) (rescale z (exp A))).derivative.eval t -
        z * (trunc (n + 1) (rescale z (exp A))).eval t| ≤ |z| ^ (n + 1) := by
  rw [eval_derivative_sub_mul_eval_trunc_rescale_exp]
  have hcoeff := n.algebraMap_one_div_factorial_mem_Icc (K := ℚ) (A := A)
  simp only [abs_mul, abs_neg, abs_pow, abs_of_nonneg hcoeff.1]
  have hz : 0 ≤ |z| ^ (n + 1) := by positivity
  exact (mul_le_of_le_one_right (mul_nonneg hz hcoeff.1) (pow_le_one₀ (abs_nonneg t) ht)).trans
    (mul_le_of_le_one_right hz hcoeff.2)

end Ordered

end TauCeti
