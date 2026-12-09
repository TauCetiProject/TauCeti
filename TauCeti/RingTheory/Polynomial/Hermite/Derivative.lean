/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

/-!
# Derivatives, recurrence, and parity of the probabilists' Hermite polynomials

Mathlib's `Mathlib/RingTheory/Polynomial/Hermite/Basic.lean` defines `Polynomial.hermite` by the
one-step recursion `hermite (n + 1) = X * hermite n - derivative (hermite n)`, develops its
coefficient API, and proves the lowering identity `Polynomial.derivative_hermite`,
`derivative (hermite n) = n * hermite (n - 1)`, and the three-term recurrence
`Polynomial.hermite_add_two`, `hermite (n + 2) = X * hermite (n + 1) - (n + 1) * hermite n`.
This file adds the iterated lowering identity
`derivative^[k] (hermite n) = n.descFactorial k • hermite (n - k)` and the three-term recurrence
evaluated at a point of any ring. The lowering identity is the algebraic content behind the
weighted-pairing integration-by-parts recursion `∫ p · H_{n+1} · w = ∫ p' · Hₙ · w` and behind
the Hermite generating function, and the three-term recurrence is the standard form
`Hₙ₊₁ = X·Hₙ - n·Hₙ₋₁` that orthogonal-polynomial arguments consume. The recurrence gives the
closed form `hermite_two : H₂ = X ^ 2 - 1`. The parity theorem records `Hₙ(-x) = (-1)ⁿ Hₙ(x)` in
any ring.

## References

* [Mathlib PR #42724](https://github.com/leanprover-community/mathlib4/pull/42724)
  (Kim Morrison), an adaptation of this file and of `GeneratingFunction.lean` for Mathlib.
-/

public section

namespace Polynomial

/-- Iterating the lowering identity: the `k`-th derivative of `Hₙ` is the descending factorial
`n (n-1) ⋯ (n-k+1)` times `H_{n-k}`. For `k > n` the descending factorial is `0` and both sides
vanish. -/
@[simp]
theorem iterate_derivative_hermite (n k : ℕ) :
    derivative^[k] (hermite n) = n.descFactorial k • hermite (n - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_smul, derivative_hermite, ← nsmul_eq_mul,
      smul_smul, Nat.descFactorial_succ, Nat.sub_sub, mul_comm]

/-- The three-term recurrence `hermite_add_two` evaluated at a point of any ring:
`H_{n+2}(x) = x H_{n+1}(x) - (n+1) Hₙ(x)`. -/
theorem aeval_hermite_add_two {R : Type*} [Ring R] (x : R) (n : ℕ) :
    aeval x (hermite (n + 2)) =
      x * aeval x (hermite (n + 1)) - (n + 1) * aeval x (hermite n) := by
  rw [hermite_add_two]
  simp

/-- The second probabilists' Hermite polynomial is `X ^ 2 - 1`. -/
theorem hermite_two : hermite 2 = X ^ 2 - 1 := by
  rw [hermite_add_two 0, hermite_one, hermite_zero]
  simp [pow_two]

/-- The second probabilists' Hermite polynomial evaluated at a point of any ring:
`H₂(x) = x ^ 2 - 1`. -/
theorem aeval_hermite_two {R : Type*} [Ring R] (x : R) : aeval x (hermite 2) = x ^ 2 - 1 := by
  rw [hermite_two]
  simp

/-! ## Parity -/

/-- **Parity of the Hermite polynomials.** `Hₙ(-x) = (-1)ⁿ Hₙ(x)` in any ring. -/
@[simp]
theorem hermite_aeval_neg {R : Type*} [Ring R] (n : ℕ) (x : R) :
    aeval (-x) (hermite n) = (-1) ^ n * aeval x (hermite n) := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  -- only monomials with `n + k` even survive, and on those `(-1) ^ k = (-1) ^ n`
  rcases Nat.even_or_odd (n + k) with h | h
  · rw [neg_pow, mul_smul_comm, neg_one_pow_congr (Nat.even_add.mp h).symm]
  · simp [coeff_hermite_of_odd_add h]

end Polynomial
