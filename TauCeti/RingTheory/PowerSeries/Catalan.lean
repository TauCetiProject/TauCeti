/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Catalan
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination

/-!
# The quadratic and the differential equation of the Catalan series over a ring

Mathlib's `PowerSeries.catalanSeries` is the generating series `C = ∑ Cₙ Xⁿ` of the Catalan numbers,
with coefficients in `ℕ`, and `PowerSeries.catalanSeries_sq_mul_X_add_one` is the identity
`C² X + 1 = C`. This file gives the quadratic equation `X C² - C + 1 = 0` for the image of `C` over
an arbitrary ring, and for a commutative ring the differential equation
`X (1 - 4 X) C′ + (1 - 2 X) C = 1`, obtained by differentiating the quadratic equation.

## Main results

* `PowerSeries.X_mul_map_catalanSeries_sq_sub_add_one`: over every ring, the image `C` of the
  Catalan series satisfies `X C² - C + 1 = 0`.
* `PowerSeries.X_mul_one_sub_four_mul_X_mul_derivative_map_catalanSeries_add`: over every
  commutative ring, it satisfies `X (1 - 4 X) C′ + (1 - 2 X) C = 1`.

## References

* R. L. Graham, D. E. Knuth and O. Patashnik, *Concrete Mathematics*, 2nd ed., Addison-Wesley,
  1994, (7.69), p. 362, for the exponent `2`.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd ed., Cambridge University Press,
  2023, Theorem 6.4.6, p. 205, for the general bound on the order of an inhomogeneous differential
  equation for an algebraic series in characteristic zero.
-/

public section

namespace PowerSeries

/-- Over every ring `R`, the image `C = ∑ Cₙ Xⁿ` of the generating series of the Catalan numbers
satisfies `X C² - C + 1 = 0`. -/
theorem X_mul_map_catalanSeries_sq_sub_add_one (R : Type*) [Ring R] :
    X * map (Nat.castRingHom R) catalanSeries ^ 2 - map (Nat.castRingHom R) catalanSeries + 1 =
      0 := by
  have h := congrArg (map (Nat.castRingHom R)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_X, map_one] at h
  rw [X_mul, sub_add_eq_add_sub, h, sub_self]

/-- Over every commutative ring `R`, the image `C = ∑ Cₙ Xⁿ` of the generating series of the Catalan
numbers satisfies the differential equation `X (1 - 4 X) C′ + (1 - 2 X) C = 1`. -/
theorem X_mul_one_sub_four_mul_X_mul_derivative_map_catalanSeries_add (R : Type*) [CommRing R] :
    X * (1 - 4 * X) * d⁄dX (map (Nat.castRingHom R) catalanSeries) +
      (1 - 2 * X) * map (Nat.castRingHom R) catalanSeries = 1 := by
  have h := X_mul_map_catalanSeries_sq_sub_add_one R
  generalize map (Nat.castRingHom R) catalanSeries = f at h ⊢
  have hd : f ^ 2 + X * (2 * f * d⁄dX f) - d⁄dX f = 0 := by
    have hd := congrArg (derivative (R := R)) h
    simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      Derivation.map_one_eq_zero, map_zero, smul_eq_mul, nsmul_eq_mul] at hd
    linear_combination hd
  -- With `u = 1 - 2 X f` one has `u f′ = f²` and `u² = 1 - 4 X`.
  linear_combination (-2 + (1 - 2 * X * f) - 4 * X ^ 2 * d⁄dX f) * h - X * (1 - 2 * X * f) * hd

end PowerSeries
