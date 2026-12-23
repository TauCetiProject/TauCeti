/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# The valuation of a polynomial ring given by the total degree

Over a domain `R` the total degree of a product of nonzero polynomials is the sum of the total
degrees, and the total degree of a sum is at most the maximum of the total degrees. So
`p ↦ exp (totalDegree p)`, with value `0` at `0`, is a valuation on `MvPolynomial σ R` with values
in `ℤᵐ⁰`. Geometrically it is the order of the pole along the hyperplane at infinity of the
projective completion of affine space. It turns a bound on the total degree into an integrality
condition, and in this form the bound passes to algebraic extensions.

## Main definitions

* `MvPolynomial.totalDegreeValuation σ R`: the valuation `p ↦ exp (totalDegree p)`.

## Main results

* `MvPolynomial.totalDegreeValuation_of_ne_zero`: its value at a nonzero polynomial.
* `MvPolynomial.totalDegreeValuation_eq_zero_iff`: only `0` has value `0`.
* `MvPolynomial.totalDegreeValuation_le_exp_iff`: the value is at most `exp n` exactly when the
  total degree is at most `n`.
-/

public section

open WithZero

namespace MvPolynomial

variable (σ R : Type*) [CommRing R] [IsDomain R]

open scoped Classical in
/-- The valuation `p ↦ exp (totalDegree p)` of the polynomial ring over a domain. -/
noncomputable def totalDegreeValuation : Valuation (MvPolynomial σ R) ℤᵐ⁰ where
  toFun p := if p = 0 then 0 else exp (p.totalDegree : ℤ)
  map_zero' := by simp
  map_one' := by simp
  map_mul' p q := by
    by_cases hp : p = 0
    · simp [hp]
    by_cases hq : q = 0
    · simp [hq]
    simp [hp, hq, totalDegree_mul_of_isDomain hp hq, exp_add]
  map_add_le_max' p q := by
    by_cases hp : p = 0
    · simp [hp]
    by_cases hq : q = 0
    · simp [hq]
    by_cases hpq : p + q = 0
    · simp [hpq]
    simpa only [hp, hq, hpq, ↓reduceIte, le_max_iff, exp_le_exp, Nat.cast_le] using
      totalDegree_add p q

variable {σ R}

/-- The total degree valuation of a nonzero polynomial is `exp` of its total degree. -/
theorem totalDegreeValuation_of_ne_zero {p : MvPolynomial σ R} (hp : p ≠ 0) :
    totalDegreeValuation σ R p = exp (p.totalDegree : ℤ) := by
  simp [totalDegreeValuation, hp]

/-- The total degree valuation vanishes only at `0`. -/
@[simp]
theorem totalDegreeValuation_eq_zero_iff {p : MvPolynomial σ R} :
    totalDegreeValuation σ R p = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ by_contra fun hp ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  exact exp_ne_zero (totalDegreeValuation_of_ne_zero hp ▸ h)

/-- The total degree valuation is at most `exp n` exactly when the total degree is at most `n`. -/
theorem totalDegreeValuation_le_exp_iff {p : MvPolynomial σ R} {n : ℕ} :
    totalDegreeValuation σ R p ≤ exp (n : ℤ) ↔ p.totalDegree ≤ n := by
  by_cases hp : p = 0
  · simp [hp]
  · simp [totalDegreeValuation_of_ne_zero hp]

/-- Nonzero constants have total degree valuation `1`. -/
@[simp]
theorem totalDegreeValuation_C {c : R} (hc : c ≠ 0) : totalDegreeValuation σ R (C c) = 1 := by
  rw [totalDegreeValuation_of_ne_zero (C_ne_zero.2 hc), totalDegree_C, Nat.cast_zero, exp_zero]

/-- The variables have total degree valuation `exp 1`. -/
@[simp]
theorem totalDegreeValuation_X (i : σ) : totalDegreeValuation σ R (X i) = exp 1 := by
  rw [totalDegreeValuation_of_ne_zero (X_ne_zero i), totalDegree_X, Nat.cast_one]

end MvPolynomial
