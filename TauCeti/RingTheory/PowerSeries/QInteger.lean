/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Algebra.Ring.QInteger
public import TauCeti.RingTheory.PowerSeries.CyclotomicSeries
import Mathlib.Algebra.Ring.Regular
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# `q`-integers and `q`-factorials in power series rings

Viewing a polynomial as a power series commutes with taking `q`-integers
(`Polynomial.coe_qInteger`). Write `t` for the variable and `q = 1 + t`. The `q`-integer
`[n]_{1 + t}` is the cyclotomic series `PowerSeries.cyclotomicSeries n`. It has constant
coefficient `[n]_1 = n`, so it is a unit of `R⟦t⟧` exactly when `n` is a unit of `R`, and a
nonzerodivisor when `R` has no zero divisors and `(n : R) ≠ 0`. At the variable `q` of `R⟦q⟧`
itself, the `q`-integers `[n]_q` with `n ≥ 1` and the `q`-factorials `[n]_q!` have constant
coefficient `1`, so they are units.

## Main results

* `Polynomial.coe_qInteger`: the power series of the polynomial `[n]_q` is `[n]_q`.
* `TauCeti.constantCoeff_qInteger_one_add_X`: the constant coefficient of `[n]_{1 + t}` is `n`.
* `TauCeti.qInteger_one_add_X_eq_cyclotomicSeries`: `[n]_{1 + t}` is the cyclotomic series of `n`.
* `TauCeti.isUnit_qInteger_one_add_X_iff`: `[n]_{1 + t}` is a unit exactly when `(n : R)` is.
* `TauCeti.isRegular_qInteger_one_add_X`: if `R` has no zero divisors, `[n]_{1 + t}` is a
  nonzerodivisor for `(n : R) ≠ 0`.
* `TauCeti.isUnit_qInteger_X`, `TauCeti.isUnit_qFactorial_X`: the `q`-integer `[n]_q`, for
  `n ≠ 0`, and the `q`-factorial `[n]_q!` are units of `R⟦q⟧`.
-/

public section

open scoped PowerSeries

namespace Polynomial

/-- The polynomial `[n]_q` is the power series `[n]_q`. -/
@[simp, norm_cast]
theorem coe_qInteger {R : Type*} [CommSemiring R] (q : R[X]) (n : ℕ) :
    ((TauCeti.QCrys.qInteger q n : R[X]) : R⟦X⟧) = TauCeti.QCrys.qInteger (q : R⟦X⟧) n :=
  TauCeti.QCrys.map_qInteger coeToPowerSeries.ringHom q n

end Polynomial

namespace TauCeti

variable {R : Type*}

/-- The constant coefficient of `[n]_{1 + t}` is `[n]_1 = n`. -/
theorem constantCoeff_qInteger_one_add_X [Semiring R] (n : ℕ) :
    PowerSeries.constantCoeff (QCrys.qInteger (1 + PowerSeries.X : R⟦X⟧) n) = n := by
  simp [QCrys.map_qInteger]

/-- The `q`-integer `[n]_{1 + t} = ∑_{i < n} (1 + t) ^ i` is the cyclotomic series
`PowerSeries.cyclotomicSeries n`. -/
theorem qInteger_one_add_X_eq_cyclotomicSeries [Semiring R] (n : ℕ) :
    QCrys.qInteger (1 + PowerSeries.X : R⟦X⟧) n = PowerSeries.cyclotomicSeries n := by
  rw [QCrys.qInteger_eq_sum, PowerSeries.cyclotomicSeries_def]

/-- The `q`-integer `[n]_{1 + t}` is a unit of `R⟦t⟧` exactly when `n`, its constant coefficient, is
a unit of `R`. -/
theorem isUnit_qInteger_one_add_X_iff [Ring R] {n : ℕ} :
    IsUnit (QCrys.qInteger (1 + PowerSeries.X : R⟦X⟧) n) ↔ IsUnit (n : R) := by
  rw [qInteger_one_add_X_eq_cyclotomicSeries, PowerSeries.isUnit_cyclotomicSeries_iff]

/-- If `R` has no zero divisors, `[n]_{1 + t}` is a nonzerodivisor of `R⟦t⟧` whenever
`(n : R) ≠ 0`, this being its constant coefficient. -/
theorem isRegular_qInteger_one_add_X [Ring R] [NoZeroDivisors R] {n : ℕ} (hn : (n : R) ≠ 0) :
    IsRegular (QCrys.qInteger (1 + PowerSeries.X : R⟦X⟧) n) :=
  IsRegular.of_ne_zero' fun h ↦ by
    have h0 := congrArg PowerSeries.constantCoeff h
    rw [constantCoeff_qInteger_one_add_X, map_zero] at h0
    exact hn h0

/-- The `q`-integer `[n]_q` at the variable `q` is a unit of `R⟦q⟧` for `n ≠ 0`, since its constant
coefficient is `[n]_0 = 1`. -/
theorem isUnit_qInteger_X [Ring R] {n : ℕ} (hn : n ≠ 0) :
    IsUnit (QCrys.qInteger (PowerSeries.X : R⟦X⟧) n) := by
  simp [PowerSeries.isUnit_iff_constantCoeff, QCrys.qInteger_eq_sum, zero_geom_sum, hn]

/-- The `q`-factorial `[n]_q!` at the variable `q` is a unit of `R⟦q⟧`, since its constant
coefficient is `[n]_0! = 1`. -/
theorem isUnit_qFactorial_X [CommRing R] (n : ℕ) :
    IsUnit (qFactorial (PowerSeries.X : R⟦X⟧) n) := by
  simp [PowerSeries.isUnit_iff_constantCoeff]

end TauCeti
