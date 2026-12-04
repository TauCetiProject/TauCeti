/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Algebra.Ring.QInteger
import Mathlib.Algebra.Ring.Regular
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# `q`-integers in power series rings

Viewing a polynomial as a power series commutes with taking `q`-integers
(`Polynomial.coe_qInteger`). Write `t` for the variable and `q = 1 + t`. The `q`-integer
`[n]_{1 + t}` has constant coefficient `[n]_1 = n`, so it is a nonzerodivisor of `R⟦t⟧` over a
domain of characteristic zero for `n ≠ 0`.

## Main results

* `Polynomial.coe_qInteger`: the power series of the polynomial `[n]_q` is `[n]_q`.
* `TauCeti.constantCoeff_qInteger_one_add_X`: the constant coefficient of `[n]_{1 + t}` is `n`.
* `TauCeti.isRegular_qInteger_one_add_X`: over a domain of characteristic zero, `[n]_{1 + t}` is a
  nonzerodivisor for `n ≠ 0`.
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

variable {R : Type*} [CommRing R]

/-- The constant coefficient of `[n]_{1 + t}` is `[n]_1 = n`. -/
theorem constantCoeff_qInteger_one_add_X (n : ℕ) :
    PowerSeries.constantCoeff (QCrys.qInteger (1 + PowerSeries.X : R⟦X⟧) n) = n := by
  simp [QCrys.map_qInteger]

/-- Over a domain of characteristic zero, `[n]_{1 + t}` is a nonzerodivisor of `R⟦t⟧` for
`n ≠ 0`, its constant coefficient being `n ≠ 0`. -/
theorem isRegular_qInteger_one_add_X [IsDomain R] [CharZero R] {n : ℕ} (hn : n ≠ 0) :
    IsRegular (QCrys.qInteger (1 + PowerSeries.X : R⟦X⟧) n) :=
  IsRegular.of_ne_zero' fun h ↦ by
    have h0 := congrArg PowerSeries.constantCoeff h
    rw [constantCoeff_qInteger_one_add_X, map_zero] at h0
    exact hn (by exact_mod_cast h0)

end TauCeti
