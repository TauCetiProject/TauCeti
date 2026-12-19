/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Catalan
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.PowerSeries.Basic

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

/-- A nonzero square constant term lifts to a square when two is nonzero in the field. -/
theorem isSquare_powerSeries_of_constantCoeff {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    {s : PowerSeries k} (h0 : constantCoeff s ≠ 0) (hs : IsSquare (constantCoeff s)) :
    IsSquare s := by
  obtain ⟨c, hc⟩ := hs
  let t : PowerSeries k := (s - C (constantCoeff s)) * C ((4 * constantCoeff s)⁻¹)
  have ht0 : constantCoeff t = 0 := by simp [t]
  have ht : HasSubst t := HasSubst.of_constantCoeff_zero' ht0
  let f : PowerSeries k := TauCeti.sqrtOneAddFour.map (Int.castRingHom k)
  have hf : f ^ 2 = 1 + 4 * X := by
    simpa only [map_pow, map_add, map_one, map_mul, map_ofNat, map_X] using
      congrArg (PowerSeries.map (Int.castRingHom k)) TauCeti.sqrtOneAddFour_sq
  let e : PowerSeries k →ₐ[k] PowerSeries k := substAlgHom ht
  have he : (e f) ^ 2 = 1 + 4 * t := by
    simpa only [map_pow, map_add, map_one, map_mul, map_ofNat, e, substAlgHom_X] using
      congrArg e hf
  have h4 : (4 : k) ≠ 0 := by
    simpa only [show (2 : k) * 2 = 4 by norm_num] using mul_ne_zero h2 h2
  have hi : C (4 * constantCoeff s) * C ((4 * constantCoeff s)⁻¹) = (1 : PowerSeries k) := by
    rw [← map_mul, mul_inv_cancel₀ (mul_ne_zero h4 h0), map_one]
  refine ⟨C c * e f, ?_⟩
  calc
    s = C (constantCoeff s) * (1 + 4 * t) := by
      symm
      calc
        _ = C (constantCoeff s) +
            (C (4 * constantCoeff s) * C ((4 * constantCoeff s)⁻¹)) *
              (s - C (constantCoeff s)) := by
          simp only [map_mul, map_ofNat, t]
          ring
        _ = s := by rw [hi]; ring
    _ = (C c * e f) * (C c * e f) := by
      rw [← he, hc, map_mul]
      ring

/-- A power-series unit is square exactly when its constant unit is square, away from two. -/
theorem isSquare_powerSeries_unit_iff_constantCoeff {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    (u : (PowerSeries k)ˣ) :
    IsSquare u ↔ IsSquare (Units.map constantCoeff.toMonoidHom u) := by
  constructor
  · exact fun hu ↦ hu.map (Units.map constantCoeff.toMonoidHom)
  · rintro ⟨c, hc⟩
    have h0 : constantCoeff (u : PowerSeries k) ≠ 0 :=
      (Units.map constantCoeff.toMonoidHom u).ne_zero
    have hs : IsSquare (constantCoeff (u : PowerSeries k)) :=
      ⟨(c : k), congrArg Units.val hc⟩
    obtain ⟨g, hg⟩ := isSquare_powerSeries_of_constantCoeff h2 h0 hs
    have hu : IsUnit (g * g) := by rw [← hg]; exact u.isUnit
    obtain ⟨v, hv⟩ := isUnit_of_mul_isUnit_left hu
    refine ⟨v, ?_⟩
    apply Units.ext
    change (u : PowerSeries k) = (v : PowerSeries k) * (v : PowerSeries k)
    simpa only [hv] using hg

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
        change constantCoeff (C (a : k)) = (a : k)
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
