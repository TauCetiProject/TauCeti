/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# First differences of a formal tail series

For normalized congruence counts, the difference between levels n and n + 1
is the mass of the exact valuation shell. Multiplication by X recovers the
unshifted identity, including the boundary term at level zero. This argument
uses only the coefficients, with no assumption about summability.
-/

public section

namespace PowerSeries

variable {R : Type*} [Ring R]

/-- Relate the generating function of successive differences to the original
series, retaining the constant term even for an unnormalized sequence. -/
theorem X_mul_mk_sub_succ (a : ℕ → R) :
    X * mk (fun n => a n - a (n + 1)) = C (a 0) + (X - 1) * mk a := by
  rw [sub_mul, one_mul]
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n => simp [coeff_succ_X_mul]

/-- The normalized counting identity for any series whose coefficients are
the successive losses of a tail sequence starting at one. -/
theorem X_mul_eq_one_add_of_coeff_sub_succ (z : PowerSeries R) (a : ℕ → R)
    (ha : a 0 = 1) (hz : ∀ n, coeff n z = a n - a (n + 1)) :
    X * z = 1 + (X - 1) * mk a := by
  have h : z = mk (fun n => a n - a (n + 1)) := by
    ext n
    rw [coeff_mk, hz]
  rw [h, X_mul_mk_sub_succ, ha, map_one]

end PowerSeries
