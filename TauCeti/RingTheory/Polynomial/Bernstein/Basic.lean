/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Tactic.LinearCombination

/-!
# Binomial moments and derivatives of Bernstein polynomials

The Bernstein polynomials `bernsteinPolynomial R n ν = C(n, ν) X ^ ν (1 - X) ^ (n - ν)` satisfy
`∑_{ν ≤ n} C(ν, k) • bernsteinPolynomial R n ν = C(n, k) • X ^ k` for every `k`. Mathlib has the
cases `k = 0` (`bernsteinPolynomial.sum`), `k = 1` (`bernsteinPolynomial.sum_smul`) and, in the
form `ν (ν - 1)`, `k = 2` (`bernsteinPolynomial.sum_mul_smul`).

For a single basis polynomial, the identity `X (1 - X) b′ₙ,ₖ = (k - n X) bₙ,ₖ` gives the
recurrence for the central moments.

The derivative of a Bernstein sum `∑_{ν ≤ n+1} c ν • bernsteinPolynomial R (n + 1) ν` is
`(n + 1) • ∑_{ν ≤ n} (c (ν + 1) - c ν) • bernsteinPolynomial R n ν`: differentiating lowers the
degree by one and replaces the coefficients by their forward differences. Over `ℝ` the Bernstein
basis is a partition of unity on `[0, 1]`, so this bounds the derivative of a Bernstein
approximation by the largest difference quotient of the sampled function.

## Main statements

* `bernsteinPolynomial.sum_choose_smul`: the identity above, over a commutative ring.
* `bernsteinPolynomial.X_mul_one_sub_X_mul_derivative`: `X (1 - X) b'ₙ,ᵥ = (ν - n X) bₙ,ᵥ`.
* `bernsteinPolynomial.derivative_sum_smul`: the derivative of a Bernstein sum.
-/

public section

open Polynomial Finset

namespace bernsteinPolynomial

variable (R : Type*) [CommRing R]

/-- The binomial moments of the Bernstein polynomials:
`∑_{ν ≤ n} C(ν, k) • bernsteinPolynomial R n ν = C(n, k) • X ^ k`. -/
theorem sum_choose_smul (n k : ℕ) :
    ∑ ν ∈ range (n + 1), ν.choose k • bernsteinPolynomial R n ν = n.choose k • X ^ k := by
  rcases lt_or_ge n k with hnk | hkn
  · rw [Nat.choose_eq_zero_of_lt hnk, zero_smul]
    exact sum_eq_zero fun ν hν => by
      rw [Nat.choose_eq_zero_of_lt (by have := mem_range.mp hν; omega), zero_smul]
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hkn
  -- the terms with `ν < k` vanish; write `ν = k + i` and use `(X + (1 - X)) ^ l = 1`
  rw [add_assoc, sum_range_add, sum_eq_zero fun ν hν => by
    rw [Nat.choose_eq_zero_of_lt (mem_range.mp hν), zero_smul], zero_add]
  have h := add_pow (X : R[X]) (1 - X) l
  rw [add_sub_cancel, one_pow] at h
  rw [← mul_one (X ^ k), h, mul_sum, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hc : ((k + i).choose k * (k + l).choose (k + i) : R[X]) =
      (k + l).choose k * l.choose i := by
    have := Nat.choose_mul (n := k + l) (k := k + i) (s := k) (by omega)
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at this
    rw [mul_comm, ← Nat.cast_mul, ← Nat.cast_mul, this]
  rw [bernsteinPolynomial, Nat.add_sub_add_left, nsmul_eq_mul, nsmul_eq_mul, pow_add]
  linear_combination (X ^ k * X ^ i * (1 - X) ^ (l - i)) * hc

/-- The derivative of a Bernstein polynomial: `X (1 - X) b'ₙ,ᵥ = (ν - n X) bₙ,ᵥ`. -/
theorem X_mul_one_sub_X_mul_derivative (n ν : ℕ) :
    X * (1 - X) * derivative (bernsteinPolynomial R n ν) =
      (C (ν : R) - C (n : R) * X) * bernsteinPolynomial R n ν := by
  rcases lt_or_ge n ν with hnν | hνn
  · rw [eq_zero_of_lt R hnν, Polynomial.derivative_zero, mul_zero, mul_zero]
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hνn
  rw [bernsteinPolynomial, Nat.add_sub_cancel_left]
  rcases ν with _ | ν <;> rcases l with _ | l <;>
    simp only [derivative_mul, derivative_pow, derivative_natCast, derivative_X,
      derivative_sub, derivative_one, map_natCast, map_add, map_one, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel] <;> ring

/-- The derivative of a Bernstein sum is the Bernstein sum of one degree less of the forward
differences of its coefficients, times the degree:
`(∑_{ν ≤ n+1} c ν • bₙ₊₁,ν)' = (n + 1) • ∑_{ν ≤ n} (c (ν + 1) - c ν) • bₙ,ν`. -/
theorem derivative_sum_smul (n : ℕ) (c : ℕ → R) :
    derivative (∑ ν ∈ range (n + 2), c ν • bernsteinPolynomial R (n + 1) ν) =
      (n + 1) • ∑ ν ∈ range (n + 1), (c (ν + 1) - c ν) • bernsteinPolynomial R n ν := by
  simp only [derivative_sum, derivative_smul]
  -- split off `ν = 0` on the left, and `ν = n + 1`, where `bₙ,ₙ₊₁ = 0`, on the right
  rw [sum_range_succ', derivative_zero, Nat.cast_add_one]
  simp_rw [derivative_succ_aux, sub_smul, sum_sub_distrib]
  have hlast := sum_range_succ (fun ν => c ν • bernsteinPolynomial R n ν) (n + 1)
  rw [eq_zero_of_lt R (Nat.lt_succ_self n), smul_zero, add_zero] at hlast
  rw [← hlast, sum_range_succ' (fun ν => c ν • bernsteinPolynomial R n ν), Nat.add_sub_cancel]
  have key (a : R) (p : R[X]) : a • ((n + 1 : R[X]) * p) = (n + 1) • a • p := by
    rw [← mul_smul_comm, ← Nat.cast_add_one, ← nsmul_eq_mul]
  simp only [mul_sub, neg_mul, smul_sub, smul_neg, smul_add, sum_sub_distrib, smul_sum, key]
  abel

end bernsteinPolynomial
