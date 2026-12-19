/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Catalan
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Hensel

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

Over a field with `2 ≠ 0`, Hensel lifting shows that a power-series unit is a square exactly
when its constant unit is a square (`TauCeti.isSquare_powerSeries_unit_iff_constantCoeff`).
In characteristic two, `1 + X` is not a square. Thus
`TauCeti.forall_isSquare_powerSeries_units_iff` characterizes when every power-series unit
is a square by the constant-unit condition and exclusion of characteristic two.

The construction uses Mathlib's `PowerSeries.catalanSeries` and its quadratic identity.
The integrality argument is that of V. Dimitrov, *A proof of the Schinzel–Zassenhaus
conjecture on polynomials*, arXiv:1912.12545v1, §2, equation (3).
-/

public section

open PowerSeries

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
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℤ))
    catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_one, map_X] at h
  have hneg := congrArg (rescale (-1 : ℤ)) h
  simp only [map_add, map_mul, map_pow, map_one, rescale_neg_one_X] at hneg
  rw [sqrtOneAddFour]
  linear_combination -4 * X * hneg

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

/-! ## Squares of units over fields -/

/-- A power-series unit is square exactly when its constant unit is square, away from two. -/
theorem isSquare_powerSeries_unit_iff_constantCoeff {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    (u : (PowerSeries k)ˣ) :
    IsSquare u ↔ IsSquare (Units.map constantCoeff.toMonoidHom u) := by
  constructor
  · exact fun hu ↦ hu.map (Units.map constantCoeff.toMonoidHom)
  · rintro ⟨c, hc⟩
    obtain ⟨g, hg, _⟩ := PowerSeries.exists_pow_eq_of_constantCoeff_eq_pow
      (n := 2) h2 c.ne_zero
      (by simpa [pow_two] using congrArg Units.val hc)
    have hu : IsUnit (g * g) := by rw [← pow_two, hg]; exact u.isUnit
    obtain ⟨v, hv⟩ := isUnit_of_mul_isUnit_left hu
    refine ⟨v, ?_⟩
    apply Units.ext
    rw [Units.val_mul]
    simpa only [hv, pow_two] using hg.symm

/-- In characteristic two, the unit 1+X has no square root. -/
theorem not_isSquare_powerSeries_one_add_X_of_two_eq_zero {k : Type*} [Field k] (h2 : (2 : k) = 0) :
    ¬ IsSquare (1 + X : PowerSeries k) := by
  rintro ⟨s, hs⟩
  have h1 : coeff 1 (s * s) = 0 := by
    rw [← pow_two, coeff_one_pow]
    simp only [Nat.cast_ofNat, h2, zero_mul]
  have he := congrArg (coeff 1) hs
  rw [h1] at he
  simp at he

/-- Every power-series unit is square exactly when the constant units are square and
characteristic two is excluded. -/
theorem forall_isSquare_powerSeries_units_iff {k : Type*} [Field k] :
    (∀ u : (PowerSeries k)ˣ, IsSquare u) ↔
      (∀ a : kˣ, IsSquare a) ∧ ringChar k ≠ 2 := by
  constructor
  · intro hall
    constructor
    · intro a
      obtain ⟨u, hu⟩ := hall (Units.map C.toMonoidHom a)
      refine ⟨Units.map constantCoeff.toMonoidHom u, ?_⟩
      apply Units.ext
      have he := congrArg (fun v : (PowerSeries k)ˣ ↦ constantCoeff (v : PowerSeries k)) hu
      have hC : constantCoeff ((Units.map C.toMonoidHom a : (PowerSeries k)ˣ) :
          PowerSeries k) = (a : k) := by
        rw [Units.coe_map]
        exact constantCoeff_C _
      rw [Units.val_mul, map_mul, hC] at he
      exact he
    · intro hc
      have h2 : (2 : k) = 0 := by
        simpa only [hc, Nat.cast_ofNat] using CharP.cast_eq_zero k (ringChar k)
      have hunit : IsUnit (1 + X : PowerSeries k) :=
        isUnit_iff_constantCoeff.mpr (by simp)
      obtain ⟨u, hu⟩ := hunit
      obtain ⟨v, hv⟩ := hall u
      apply not_isSquare_powerSeries_one_add_X_of_two_eq_zero h2
      refine ⟨(v : PowerSeries k), ?_⟩
      rw [← hu]
      exact congrArg Units.val hv
  · rintro ⟨hk, hc⟩ u
    exact (isSquare_powerSeries_unit_iff_constantCoeff (Ring.two_ne_zero hc) u).mpr (hk _)

end TauCeti
