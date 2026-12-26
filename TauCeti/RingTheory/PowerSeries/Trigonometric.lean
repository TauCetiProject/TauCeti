/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Module.Rat
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp

/-!
# Formal derivatives of sine and cosine, and the hyperbolic functions

Over a commutative `ℚ`-algebra `A`, Mathlib's formal power series `PowerSeries.sin A` and
`PowerSeries.cos A` satisfy the differential equations of sine and cosine,
`d/dX sin = cos` and `d/dX cos = -sin`, and the Pythagorean identity `sin² + cos² = 1`. No
convergence is involved: these are identities of formal power series.

These are the facts behind the formal identities `tan′ = 1 + tan²` and `sec′ = tan · sec`, which
identify the exponential generating function of the Euler zigzag numbers with `sec X + tan X`.

The file also defines the formal power series `cosh = ∑ X^(2n) / (2n)!` and
`sinh = ∑ X^(2n+1) / (2n+1)!`, the even and odd parts of the exponential series. They satisfy
`d/dX cosh = sinh`, `d/dX sinh = cosh` and `cosh² - sinh² = 1`, so they are a fundamental system of
solutions of `y'' = y`.

## Main definitions

* `PowerSeries.cosh A`, `PowerSeries.sinh A`: the formal hyperbolic cosine and sine.

## Main results

* `PowerSeries.derivative_sin`: `d/dX sin = cos`.
* `PowerSeries.derivative_cos`: `d/dX cos = -sin`.
* `PowerSeries.sin_sq_add_cos_sq`: `sin² + cos² = 1`.
* `PowerSeries.cosh_add_sinh`: `cosh + sinh = exp`.
* `PowerSeries.derivative_cosh`, `PowerSeries.derivative_sinh`: `d/dX cosh = sinh` and
  `d/dX sinh = cosh`.
* `PowerSeries.cosh_sq_sub_sinh_sq`: `cosh² - sinh² = 1`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Cambridge University Press,
  2012, Section 1.6.1, proof of Proposition 1.6.1.
-/

public section

namespace PowerSeries

open Nat

section Ring

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- The `n`-th coefficient of `sin`. -/
@[simp]
theorem coeff_sin (n : ℕ) :
    coeff n (sin A) = if Even n then 0 else algebraMap ℚ A ((-1) ^ (n / 2) / n !) :=
  coeff_mk _ _

/-- The `n`-th coefficient of `cos`. -/
@[simp]
theorem coeff_cos (n : ℕ) :
    coeff n (cos A) = if Even n then algebraMap ℚ A ((-1) ^ (n / 2) / n !) else 0 :=
  coeff_mk _ _

/-- The constant coefficient of `sin` is `0`. -/
@[simp]
theorem constantCoeff_sin : constantCoeff (sin A) = 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply]

/-- The constant coefficient of `cos` is `1`. -/
@[simp]
theorem constantCoeff_cos : constantCoeff (cos A) = 1 := by
  simp [← coeff_zero_eq_constantCoeff_apply]

variable (A) in
/-- The formal hyperbolic cosine `∑ X^(2n) / (2n)!`, the even part of `PowerSeries.exp A`. -/
def cosh : A⟦X⟧ := mk fun n ↦ if Even n then algebraMap ℚ A (1 / n !) else 0

variable (A) in
/-- The formal hyperbolic sine `∑ X^(2n+1) / (2n+1)!`, the odd part of `PowerSeries.exp A`. -/
def sinh : A⟦X⟧ := mk fun n ↦ if Even n then 0 else algebraMap ℚ A (1 / n !)

/-- The `n`-th coefficient of `cosh`. -/
@[simp]
theorem coeff_cosh (n : ℕ) :
    coeff n (cosh A) = if Even n then algebraMap ℚ A (1 / n !) else 0 :=
  coeff_mk _ _

/-- The `n`-th coefficient of `sinh`. -/
@[simp]
theorem coeff_sinh (n : ℕ) :
    coeff n (sinh A) = if Even n then 0 else algebraMap ℚ A (1 / n !) :=
  coeff_mk _ _

/-- The constant coefficient of `cosh` is `1`. -/
@[simp]
theorem constantCoeff_cosh : constantCoeff (cosh A) = 1 := by
  simp [← coeff_zero_eq_constantCoeff_apply]

/-- The constant coefficient of `sinh` is `0`. -/
@[simp]
theorem constantCoeff_sinh : constantCoeff (sinh A) = 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply]

variable (A) in
/-- The exponential series is the sum of its even and odd parts. -/
@[simp]
theorem cosh_add_sinh : cosh A + sinh A = exp A := by
  ext n
  rw [map_add, coeff_cosh, coeff_sinh, coeff_exp]
  split_ifs <;> simp

/-- The hyperbolic cosine is natural in the coefficients. -/
@[simp]
theorem map_cosh {A' : Type*} [Ring A'] [Algebra ℚ A'] (f : A →+* A') :
    PowerSeries.map f (cosh A) = cosh A' := by
  ext n
  rw [coeff_map, coeff_cosh, coeff_cosh]
  split_ifs
  · exact f.map_rat_algebraMap _
  · exact map_zero f

/-- The hyperbolic sine is natural in the coefficients. -/
@[simp]
theorem map_sinh {A' : Type*} [Ring A'] [Algebra ℚ A'] (f : A →+* A') :
    PowerSeries.map f (sinh A) = sinh A' := by
  ext n
  rw [coeff_map, coeff_sinh, coeff_sinh]
  split_ifs
  · exact map_zero f
  · exact f.map_rat_algebraMap _

end Ring

section CommRing

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Multiplying the `(n + 1)`-th coefficient `c / (n + 1)!` of a power series by `n + 1` gives
`c / n!`. -/
private theorem algebraMap_div_factorial_succ_mul (c : ℚ) (n : ℕ) :
    algebraMap ℚ A (c / (n + 1)!) * (n + 1) = algebraMap ℚ A (c / n !) := by
  have : (n + 1 : A) = algebraMap ℚ A (n + 1) := by simp
  rw [this, ← map_mul, factorial_succ, Nat.cast_mul]
  congr 1
  push_cast
  field_simp

/-- **The derivative of sine.** `d/dX sin = cos`. -/
@[simp]
theorem derivative_sin : d⁄dX (sin A) = cos A := by
  ext n
  rw [coeff_derivative, coeff_sin, coeff_cos, ite_mul, zero_mul,
    algebraMap_div_factorial_succ_mul]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : (k + k + 1) / 2 = (k + k) / 2 := by omega
    simp [Nat.even_add_one, hk]
  · simp [parity_simps]

/-- **The derivative of cosine.** `d/dX cos = -sin`. -/
@[simp]
theorem derivative_cos : d⁄dX (cos A) = -sin A := by
  ext n
  rw [coeff_derivative, map_neg, coeff_sin, coeff_cos, ite_mul, zero_mul,
    algebraMap_div_factorial_succ_mul]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp [Nat.even_add_one]
  · have hk : (2 * k + 1 + 1) / 2 = (2 * k + 1) / 2 + 1 := by omega
    simp [parity_simps, hk, pow_succ, ← map_neg, neg_div]

/-- **The Pythagorean identity.** `sin² + cos² = 1` in `A⟦X⟧`. -/
@[simp]
theorem sin_sq_add_cos_sq : sin A ^ 2 + cos A ^ 2 = 1 := by
  have : HasUniqueDiv A := .of_module_rat A
  refine derivative.ext ?_ (by simp)
  simp only [map_add, derivative_pow, derivative_sin, derivative_cos, derivative_one]
  ring

/-- **The Pythagorean identity.** `cos² + sin² = 1` in `A⟦X⟧`. -/
@[simp]
theorem cos_sq_add_sin_sq : cos A ^ 2 + sin A ^ 2 = 1 := by
  rw [add_comm, sin_sq_add_cos_sq]

/-- **The derivative of the hyperbolic cosine.** `d/dX cosh = sinh`. -/
@[simp]
theorem derivative_cosh : d⁄dX (cosh A) = sinh A := by
  ext n
  rw [coeff_derivative, coeff_cosh, coeff_sinh, ite_mul, zero_mul,
    algebraMap_div_factorial_succ_mul]
  rcases Nat.even_or_odd n with h | h <;> simp [parity_simps, h]

/-- **The derivative of the hyperbolic sine.** `d/dX sinh = cosh`. -/
@[simp]
theorem derivative_sinh : d⁄dX (sinh A) = cosh A := by
  ext n
  rw [coeff_derivative, coeff_cosh, coeff_sinh, ite_mul, zero_mul,
    algebraMap_div_factorial_succ_mul]
  rcases Nat.even_or_odd n with h | h <;> simp [parity_simps, h]

/-- **The hyperbolic Pythagorean identity.** `cosh² - sinh² = 1` in `A⟦X⟧`. -/
@[simp]
theorem cosh_sq_sub_sinh_sq : cosh A ^ 2 - sinh A ^ 2 = 1 := by
  have : HasUniqueDiv A := .of_module_rat A
  refine derivative.ext ?_ (by simp)
  simp only [map_sub, derivative_pow, derivative_sinh, derivative_cosh, derivative_one]
  ring

end CommRing

end PowerSeries
