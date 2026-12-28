/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.PowerSeries.Binomial
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic

/-!
# Jacobi polynomials as coefficients of products of binomial series

Over a commutative `ℚ`-algebra, the value of the Jacobi polynomial `Pₙ^{(α,β)}` at `1 + 2u` is the
coefficient of `Xⁿ` in `(1 + (1 + u) X)^{α+n} (1 + u X)^{β+n}`, where the powers are the formal
binomial series. At `x = 1 + 2u` the two bases are `1 + (x + 1) X / 2` and `1 + (x - 1) X / 2`.

Splitting off the `n`-th power of `Φ = (1 + (1 + u) X) (1 + u X)` gives the coefficient of `Xⁿ` in
`F Φⁿ` with `F = (1 + (1 + u) X)^α (1 + u X)^β` independent of `n`, which is the form that occurs
in the Lagrange–Bürmann formula.

## Main results

* `Polynomial.eval_one_add_two_mul_jacobi_eq_coeff`: `Pₙ^{(α,β)}(1 + 2u)` as a coefficient of
  `(1 + (1 + u) X)^{α+n} (1 + u X)^{β+n}`.
* `Polynomial.eval_one_add_two_mul_jacobi_eq_coeff_mul_pow`: the same value as the coefficient of
  `Xⁿ` in `F Φⁿ`.

## References

* G. Szegő, *Orthogonal Polynomials*, AMS Colloquium Publications 23, Chapter IV, §4.4.
-/

public section

open Finset PowerSeries

namespace Polynomial

variable {R : Type*} [CommRing R] [Algebra ℚ R] [BinomialRing R]

/-- The value `Pₙ^{(α,β)}(1 + 2u)` of the Jacobi polynomial is the coefficient of `Xⁿ` in the
product of binomial series `(1 + (1 + u) X)^{α+n} (1 + u X)^{β+n}`. -/
theorem eval_one_add_two_mul_jacobi_eq_coeff (α β u : R) (n : ℕ) :
    (jacobi α β n).eval (1 + 2 * u) = PowerSeries.coeff n
      (rescale (1 + u) (binomialSeries R (α + n)) * rescale u (binomialSeries R (β + n))) := by
  rw [eval_one_add_two_mul_jacobi, mul_comm (rescale (1 + u) _), PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i hi ↦ ?_
  have hn : (n : R) = i + (n - i : ℕ) := by
    rw [← Nat.cast_add, Nat.add_sub_cancel' (mem_range_succ_iff.1 hi)]
  have hβ : β + (n - i : ℕ) + i = β + n := by rw [hn]; ring
  have hα : α + i + (n - i : ℕ) = α + n := by rw [hn]; ring
  simp only [jacobiCoeff_eq_choose_mul_choose, hα, hβ, coeff_rescale, binomialSeries_coeff,
    smul_eq_mul, mul_one]
  ring

/-- The value `Pₙ^{(α,β)}(1 + 2u)` of the Jacobi polynomial is the coefficient of `Xⁿ` in
`F Φⁿ`, where `F = (1 + (1 + u) X)^α (1 + u X)^β` is a product of binomial series and
`Φ = (1 + (1 + u) X) (1 + u X)`. -/
theorem eval_one_add_two_mul_jacobi_eq_coeff_mul_pow (α β u : R) (n : ℕ) :
    (jacobi α β n).eval (1 + 2 * u) = PowerSeries.coeff n
      (rescale (1 + u) (binomialSeries R α) * rescale u (binomialSeries R β) *
        ((1 + PowerSeries.C (1 + u) * PowerSeries.X) *
          (1 + PowerSeries.C u * PowerSeries.X)) ^ n) := by
  have h (a r : R) : rescale a (binomialSeries R (r + n)) =
      rescale a (binomialSeries R r) * (1 + PowerSeries.C a * PowerSeries.X) ^ n := by
    rw [binomialSeries_add, binomialSeries_nat, map_mul, map_pow, map_add, map_one, rescale_X]
  rw [eval_one_add_two_mul_jacobi_eq_coeff, h, h, mul_pow, mul_mul_mul_comm]

end Polynomial
