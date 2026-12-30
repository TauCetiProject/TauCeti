/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.RingTheory.Binomial
import Mathlib.GroupTheory.GroupAction.Ring
import TauCeti.RingTheory.Binomial

/-!
# Double factorials and generalized binomial coefficients at half-integers

The quotient `(y + 2m)‼ / y‼` of two double factorials of equal parity is the product of the `m`
factors `y + 2, y + 4, …, y + 2m`, hence `2 ^ m m!` times the generalized binomial coefficient
`C(y / 2 + m, m)`. For even `y` this is a binomial coefficient of natural numbers; for odd `y` its
upper argument is a half-integer. `Nat.cast_doubleFactorial_add_two_mul` states this in a binomial
ring, not necessarily commutative or associative, with an element `x` such that `2 x = y + 2m`,
without division.
-/

public section

open scoped Nat

namespace Nat

/-- The quotient of two double factorials of equal parity as a generalized binomial coefficient:
`(y + 2m)‼ = 2 ^ m m! C(x, m) y‼` for an element `x` of a binomial ring with
`2 x = y + 2m`. The ring need not be commutative or associative. -/
theorem cast_doubleFactorial_add_two_mul {R : Type*} [NonAssocRing R] [Pow R ℕ]
    [NatPowAssoc R] [BinomialRing R] {x : R} (y m : ℕ) (hx : 2 * x = y + 2 * m) :
    ((y + 2 * m)‼ : R) = 2 ^ m * (m ! * Ring.choose x m) * y‼ := by
  -- natural numbers commute and associate with everything: write the right side as a multiple
  suffices h : ((y + 2 * m)‼ : R) = (2 ^ m * m ! * y‼) • Ring.choose x m by
    have h2 : (2 : R) ^ m = (2 ^ m : ℕ) := by rw [cast_npow, cast_ofNat]
    rw [h, h2, ← nsmul_eq_mul, ← nsmul_eq_mul, ← nsmul_eq_mul', smul_smul, smul_smul]
    congr 1
    ring
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hx' : 2 * (x - 1) = (y : R) + 2 * m := by
      rw [mul_sub, hx, cast_succ, mul_add]
      abel
    have hidx : y + 2 * (m + 1) = y + 2 * m + 2 := by ring
    have hy : ((y + 2 * m + 2 : ℕ) : R) = 2 • x := by
      rw [nsmul_eq_mul, cast_ofNat, hx, ← hidx]
      push_cast
      rfl
    have hc : x * Ring.choose (x - 1) m = (m + 1) • Ring.choose x (m + 1) := by
      rw [nsmul_eq_mul, cast_succ, TauCeti.Ring.add_one_mul_choose_add_one]
    rw [hidx, doubleFactorial_add_two, cast_mul, ih hx', hy, mul_smul_comm, smul_mul_assoc, hc,
      smul_smul, smul_smul, factorial_succ]
    congr 1
    ring

end Nat
