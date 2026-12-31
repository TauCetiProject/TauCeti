/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Log.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The unit `log (1 + X) / X`

This file packages the formal power series

`u = 1 - X/2 + X²/3 - ⋯`

whose product with `X` is Mathlib's formal series `PowerSeries.log`.  Its constant coefficient is
one, so it is a unit.  The logarithmic coordinate changes used in Zhu theory require all integer
powers of this unit.

The construction and proofs follow the square-bracket calculations of Fedor K. Popov and
Leonardo Rastelli in *Vertex Operator Algebras in Lean*, developed with Claude.
-/

public section

namespace PowerSeries

variable (K : Type*) [Field K] [Algebra ℚ K]

/-- The formal unit series `u = log (1 + X) / X`. -/
noncomputable def logUnitSeries : K⟦X⟧ :=
  mk fun n ↦ (-1 : K) ^ n / (n + 1 : K)

omit [Algebra ℚ K] in
/-- The coefficients of `logUnitSeries`. -/
theorem coeff_logUnitSeries (n : ℕ) :
    coeff n (logUnitSeries K) = (-1 : K) ^ n / (n + 1 : K) := by
  rw [logUnitSeries, coeff_mk]

/-- Multiplication by `X` recovers Mathlib's formal logarithm series. -/
theorem X_mul_logUnitSeries : X * logUnitSeries K = log K := by
  let _ : CharZero K := algebraRat.charZero K
  ext n
  rcases n with _ | n
  · simp [coeff_zero_X_mul]
  · rw [coeff_succ_X_mul, coeff_logUnitSeries, coeff_log_eq_neg_one_pow_div]
    congr 1
    · rw [pow_succ]
      ring
    · push_cast
      rfl

omit [Algebra ℚ K] in
/-- The constant coefficient of `logUnitSeries` is one. -/
@[simp] theorem constantCoeff_logUnitSeries : constantCoeff (logUnitSeries K) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_logUnitSeries]
  norm_num

omit [Algebra ℚ K] in
/-- The series `log (1 + X) / X` is a unit. -/
theorem isUnit_logUnitSeries : IsUnit (logUnitSeries K) :=
  isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_logUnitSeries]; exact isUnit_one)

omit [Algebra ℚ K] in
/-- The unit `log (1 + X) / X`, whose integer powers implement logarithmic coordinates. -/
noncomputable def logUnit : K⟦X⟧ˣ :=
  (isUnit_logUnitSeries K).unit

omit [Algebra ℚ K] in
/-- The underlying series of `logUnit` is `logUnitSeries`. -/
@[simp] theorem coe_logUnit : (logUnit K : K⟦X⟧) = logUnitSeries K :=
  IsUnit.unit_spec _

/-- The Euler derivative of `logUnitSeries` has coefficients `(-1)ⁿ`. -/
theorem coeff_logUnitSeries_add_X_mul_derivative (n : ℕ) :
    coeff n (logUnitSeries K + X * d⁄dX (logUnitSeries K)) = (-1 : K) ^ n := by
  let _ : CharZero K := algebraRat.charZero K
  rw [map_add]
  rcases n with _ | n
  · rw [coeff_logUnitSeries, coeff_zero_X_mul]
    norm_num
  · rw [coeff_logUnitSeries, coeff_succ_X_mul, coeff_derivative, coeff_logUnitSeries]
    have hn : ((n + 1 : ℕ) : K) + 1 ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (n + 1)
    rw [div_mul_eq_mul_div, ← add_div, div_eq_iff hn]
    push_cast
    ring

/-- The defining ODE of `u = log (1 + X) / X`:
`(1 + X) * (u + X * u') = 1`. -/
theorem one_add_X_mul_logUnitSeries_add_X_mul_derivative :
    (1 + X) * (logUnitSeries K + X * d⁄dX (logUnitSeries K)) = 1 := by
  ext n
  rcases n with _ | n
  · simp
  · rw [add_mul, one_mul, map_add, coeff_logUnitSeries_add_X_mul_derivative,
      coeff_succ_X_mul, coeff_logUnitSeries_add_X_mul_derivative, coeff_one]
    simp only [Nat.succ_ne_zero, ite_false, pow_succ]
    ring

end PowerSeries
