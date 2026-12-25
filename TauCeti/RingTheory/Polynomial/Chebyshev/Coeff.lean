/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.LinearCombination

/-!
# The highest coefficients of the Chebyshev polynomials

Over every commutative ring, the Chebyshev polynomial of the first kind `T R n` begins
`2 ^ (n - 1) X ^ n + 0 X ^ (n - 1) - n 2 ^ (n - 3) X ^ (n - 2) + ⋯`. This file proves the degree
bound and the values of these three coefficients. The third one is stated after multiplication by
`2`, as `2 [X ^ n] T R (n + 2) = -(n + 2) 2 ^ n`, so that no exponent is truncated; it shows that
the coefficient is nonzero whenever `n + 2` and `2` are nonzero in a domain.

## Main results

* `Polynomial.Chebyshev.natDegree_T_le`: `T R n` has degree at most `|n|`.
* `Polynomial.Chebyshev.coeff_T_add_one_self`: the coefficient of `X ^ (n + 1)` in `T R (n + 1)`.
* `Polynomial.Chebyshev.coeff_T_add_one`: the coefficient of `X ^ n` in `T R (n + 1)` is `0`.
* `Polynomial.Chebyshev.two_mul_coeff_T_add_two`: the coefficient of `X ^ n` in `T R (n + 2)`.
-/

public section

namespace Polynomial.Chebyshev

variable (R : Type*) [CommRing R]

/-- Over every commutative ring, `T R n` has degree at most `|n|`. Over a domain with `2 ≠ 0` the
degree is `|n|`, by `Polynomial.Chebyshev.natDegree_T`. -/
theorem natDegree_T_le (n : ℤ) : (T R n).natDegree ≤ n.natAbs := by
  rw [← map_T (Int.castRingHom R)]
  exact natDegree_map_le.trans (natDegree_T ℤ n).le

/-- The coefficient of `X ^ (n + 1)` in `T R (n + 1)` is `2 ^ n`, over every commutative ring. -/
@[simp]
theorem coeff_T_add_one_self (n : ℕ) : (T R (n + 1)).coeff (n + 1) = 2 ^ n := by
  have h := leadingCoeff_T ℤ (n + 1)
  rw [leadingCoeff, natDegree_T, show ((n : ℤ) + 1).natAbs = n + 1 by omega,
    Nat.add_sub_cancel] at h
  rw [← map_T (Int.castRingHom R), coeff_map, h, map_pow, map_ofNat]

/-- The coefficient of `X ^ n` in `T R (n + 1)` vanishes. -/
@[simp]
theorem coeff_T_add_one (n : ℕ) : (T R (n + 1)).coeff n = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (T R n).coeff (n + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((natDegree_T_le R n).trans_lt (by simp))
    rw [Nat.cast_succ, add_assoc, one_add_one_eq_two, T_add_two, coeff_sub, mul_assoc,
      coeff_ofNat_mul, coeff_X_mul, ih, h, mul_zero, sub_zero]

/-- Twice the coefficient of `X ^ n` in `T R (n + 2)` is `-(n + 2) 2 ^ n`. -/
theorem two_mul_coeff_T_add_two (n : ℕ) :
    2 * (T R (n + 2)).coeff n = -((n + 2) * 2 ^ n) := by
  induction n with
  | zero => simp [T_two, coeff_ofNat_mul]
  | succ n ih =>
    have h : T R ((n + 1 : ℕ) + 2) = 2 * (X * T R (n + 2)) - T R (n + 1) := by
      rw [T_add_two, Nat.cast_succ, add_assoc, one_add_one_eq_two, mul_assoc]
    rw [h, coeff_sub, coeff_ofNat_mul, coeff_X_mul, coeff_T_add_one_self, Nat.cast_succ]
    linear_combination 2 * ih

end Polynomial.Chebyshev
