/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Catalan
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Catalan
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# An integral square root of `1 + 4X`

The series `TauCeti.sqrtOneAddFour` has constant coefficient `1`, square `1 + 4X`, and
coefficient `2 * (-1)^n * catalan n` at `X^(n+1)`. In particular, the square root has
integer coefficients despite the denominators in the binomial expansion of `(1 + 4X)^(1/2)`.
This is the universal series used to construct integral square roots of polynomials that
are squares modulo `4`. Over any commutative ring `R` and for `p ≠ 0`, its image with `X` replaced
by `X ^ p` is a square root of `1 + 4X ^ p` (`TauCeti.expand_map_sqrtOneAddFour_sq`), and without
zero divisors it is the only one with constant coefficient `1`
(`TauCeti.eq_expand_map_sqrtOneAddFour`); the case `p = 1` over `ℤ` is
`TauCeti.existsUnique_sq_eq_one_add_four_X`.

Its derivative `S'` satisfies `S S' = 2` (`TauCeti.sqrtOneAddFour_mul_derivative`), and the
coefficients of its powers are given in closed form by
`TauCeti.factorial_mul_doubleFactorial_mul_coeff_sqrtOneAddFour_pow`:
`p! (n - 2p)‼ [X^p] √(1 + 4X)ⁿ = 2^p n‼` for `2p ≤ n + 1`, with `(-1)‼ = 1` for `2p = n + 1`.

The construction uses Mathlib's `PowerSeries.catalanSeries` and its quadratic identity.
The integrality argument is that of V. Dimitrov, *A proof of the Schinzel–Zassenhaus
conjecture on polynomials*, arXiv:1912.12545v1, §2, equation (3).
-/

public section

open PowerSeries
open scoped Nat

namespace TauCeti

/-- The integral square root of `1 + 4X` with constant coefficient `1`, written using
Catalan numbers as `1 + 2X * C(-X)`. -/
noncomputable def sqrtOneAddFour : ℤ⟦X⟧ :=
  1 + 2 * X * rescale (-1) (catalanSeries.map (Nat.castRingHom ℤ))

/-- The constant coefficient fixes the choice of sign of the square root. -/
@[simp]
theorem constantCoeff_sqrtOneAddFour : constantCoeff sqrtOneAddFour = 1 := by
  simp [sqrtOneAddFour]

/-- The nonconstant coefficients of the integral square root are signed Catalan numbers. -/
@[simp]
theorem coeff_succ_sqrtOneAddFour (n : ℕ) :
    coeff (n + 1) sqrtOneAddFour = 2 * (-1 : ℤ) ^ n * catalan n := by
  simp [sqrtOneAddFour, mul_assoc, coeff_rescale]

/-- The Catalan series gives a square root of `1 + 4X` over the integers. -/
@[simp]
theorem sqrtOneAddFour_sq : sqrtOneAddFour ^ 2 = 1 + 4 * X := by
  have hneg := congrArg (rescale (-1 : ℤ)) (X_mul_map_catalanSeries_sq_sub_add_one ℤ)
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, rescale_neg_one_X] at hneg
  rw [sqrtOneAddFour]
  linear_combination -4 * X * hneg

/-- The square root `S = √(1 + 4X)` satisfies `S S' = 2`. -/
@[simp]
theorem sqrtOneAddFour_mul_derivative : sqrtOneAddFour * d⁄dX sqrtOneAddFour = 2 := by
  have h := congrArg (d⁄dX) sqrtOneAddFour_sq
  rw [derivative_pow, map_add, derivative_one, ← map_ofNat (C (R := ℤ)) 4, derivative_C_mul_X] at h
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, zero_add] at h
  rw [map_ofNat] at h
  exact mul_left_cancel₀ (two_ne_zero (α := ℤ⟦X⟧)) (by linear_combination h)

/-- The differential equation `(1 + 4X) (Sⁿ)' = 2n Sⁿ` of the powers of `S = √(1 + 4X)`. -/
private theorem one_add_four_X_mul_derivative_sqrtOneAddFour_pow {n : ℕ} :
    (1 + 4 * X) * d⁄dX (sqrtOneAddFour ^ n) = 2 * (n : ℤ⟦X⟧) * sqrtOneAddFour ^ n := by
  rw [← sqrtOneAddFour_sq, derivative_pow]
  cases n with
  | zero => rw [Nat.cast_zero]; ring
  | succ n =>
    rw [Nat.add_sub_cancel]
    push_cast
    linear_combination ((n : ℤ⟦X⟧) + 1) * sqrtOneAddFour ^ (n + 1) * sqrtOneAddFour_mul_derivative

/-- The binomial expansion of the powers of `S = √(1 + 4X)` with cleared denominators: for
`2p ≤ n + 1`, `p! (n - 2p)‼ [X^p] Sⁿ = 2^p n‼`. For `2p = n + 1`, the truncated double factorial
`(n - 2p)‼ = 0‼ = 1` has the value of the usual convention `(-1)‼ = 1`. -/
theorem factorial_mul_doubleFactorial_mul_coeff_sqrtOneAddFour_pow {n p : ℕ} (h : 2 * p ≤ n + 1) :
    (p ! * (n - 2 * p)‼ * coeff p (sqrtOneAddFour ^ n) : ℤ) = 2 ^ p * n‼ := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hrec : ((p : ℤ) + 1) * coeff (p + 1) (sqrtOneAddFour ^ n) =
        2 * (n - 2 * p) * coeff p (sqrtOneAddFour ^ n) := by
      have hd := congrArg (coeff p) (one_add_four_X_mul_derivative_sqrtOneAddFour_pow (n := n))
      -- `simp only`: the default simp set would expand the derivative of the power.
      simp only [add_mul, one_mul, mul_assoc, map_add, coeff_ofNat_mul, coeff_natCast_mul,
        coeff_X_mul_derivative, coeff_derivative] at hd
      linear_combination hd
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 * p + 1 := ⟨n - (2 * p + 1), by omega⟩
    have ih := ih (by omega)
    rw [show k + 2 * p + 1 - 2 * p = k + 1 by omega, Nat.doubleFactorial_add_one] at ih
    rw [show k + 2 * p + 1 - 2 * (p + 1) = k - 1 by omega, Nat.factorial_succ]
    push_cast at ih hrec ⊢
    linear_combination (p ! * (k - 1)‼ : ℤ) * hrec + 2 * ih

section Map

variable {R : Type*} [CommRing R] (p : ℕ) (hp : p ≠ 0)

/-- Over any commutative ring, the image of `√(1 + 4X)` with `X` replaced by `X ^ p` squares to
`1 + 4X ^ p`. -/
@[simp]
theorem expand_map_sqrtOneAddFour_sq :
    expand p hp (sqrtOneAddFour.map (Int.castRingHom R)) ^ 2 = 1 + 4 * X ^ p := by
  have h := congrArg (fun f ↦ expand p hp (f.map (Int.castRingHom R))) sqrtOneAddFour_sq
  simpa only [map_pow, map_add, map_one, map_mul, map_ofNat, map_X, expand_X] using h

/-- Over a commutative ring without zero divisors, the image of `√(1 + 4X)` with `X` replaced by
`X ^ p` is the only power series with constant coefficient `1` and square `1 + 4X ^ p`. -/
theorem eq_expand_map_sqrtOneAddFour [NoZeroDivisors R] {f : R⟦X⟧} (hf : constantCoeff f = 1)
    (hsq : f ^ 2 = 1 + 4 * X ^ p) :
    f = expand p hp (sqrtOneAddFour.map (Int.castRingHom R)) := by
  set g := expand p hp (sqrtOneAddFour.map (Int.castRingHom R))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans (expand_map_sqrtOneAddFour_sq p hp).symm)
    with h | h
  · exact h
  -- If `f = -g`, the constant coefficients give `1 = -1`, so `2 = 0` and `-g = g`.
  · have hc : (2 : R) = 0 := by
      have := congrArg constantCoeff h
      simp only [hf, map_neg, constantCoeff_expand, constantCoeff_map,
        constantCoeff_sqrtOneAddFour, map_one] at this
      linear_combination this
    have h2 : (2 : R⟦X⟧) = 0 := by
      rw [← map_ofNat (C (R := R)) 2, hc, map_zero]
    linear_combination h - g * h2

end Map

/-- The integral square root with constant coefficient `1` is unique. -/
theorem existsUnique_sq_eq_one_add_four_X :
    ∃! S : ℤ⟦X⟧, constantCoeff S = 1 ∧ S ^ 2 = 1 + 4 * X := by
  refine ⟨sqrtOneAddFour, ⟨constantCoeff_sqrtOneAddFour, sqrtOneAddFour_sq⟩, ?_⟩
  rintro S ⟨hS, hsq⟩
  simpa using eq_expand_map_sqrtOneAddFour 1 one_ne_zero hS (by rwa [pow_one])

-- The first coefficients distinguish this series from the square root of `1 - 4X`.
example : coeff 1 sqrtOneAddFour = 2 := by
  simp

example : coeff 2 sqrtOneAddFour = -2 := by
  simp

example : coeff 3 sqrtOneAddFour = 4 := by
  simp [catalan_two]

example : coeff 4 sqrtOneAddFour = -10 := by
  simp [catalan_three]

end TauCeti
