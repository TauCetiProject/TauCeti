/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Binomial

/-!
# Double factorials and generalized binomial coefficients at half-integers

The quotient `(y + 2m)‼ / y‼` of two double factorials of equal parity is the product of the `m`
factors `y + 2, y + 4, …, y + 2m`, hence `2 ^ m m!` times the generalized binomial coefficient
`C(y / 2 + m, m)`. For even `y` this is a binomial coefficient of natural numbers; for odd `y` its
upper argument is a half-integer. `Nat.cast_doubleFactorial_add_two_mul` states this in a binomial
ring with an element `x` such that `2 x = y + 2m`, without division.
-/

public section

open scoped Nat

namespace Nat

/-- The quotient of two double factorials of equal parity as a generalized binomial coefficient:
`(y + 2m)‼ = 2 ^ m m! C(x, m) y‼` in every commutative binomial ring in which `2 x = y + 2m`. -/
theorem cast_doubleFactorial_add_two_mul {R : Type*} [CommRing R] [BinomialRing R] {x : R}
    (y m : ℕ) (hx : 2 * x = y + 2 * m) :
    ((y + 2 * m)‼ : R) = 2 ^ m * (m ! * Ring.choose x m) * y‼ := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have h := ih (x := x - 1) (by push_cast at hx; linear_combination hx)
    have hc := TauCeti.Ring.add_one_mul_choose_add_one x m
    have hidx : y + 2 * (m + 1) = y + 2 * m + 2 := by ring
    rw [hidx, doubleFactorial_add_two, cast_mul, h, factorial_succ]
    push_cast at hx ⊢
    linear_combination (-(2 : R) ^ m * (m ! * Ring.choose (x - 1) m) * y‼) * hx -
      2 ^ (m + 1) * (m ! : R) * y‼ * hc

end Nat
