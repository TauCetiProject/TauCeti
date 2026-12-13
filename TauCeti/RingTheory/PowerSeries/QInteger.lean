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
`[n]_{1 + t}` has constant coefficient `[n]_1 = n`, so it is a nonzerodivisor of `R⟦t⟧` when `R`
has no zero divisors and `(n : R) ≠ 0`.

## Main results

* `Polynomial.coe_qInteger`: the power series of the polynomial `[n]_q` is `[n]_q`.
* `TauCeti.constantCoeff_qInteger_one_add_X`: the constant coefficient of `[n]_{1 + t}` is `n`.
* `TauCeti.isRegular_qInteger_one_add_X`: if `R` has no zero divisors, `[n]_{1 + t}` is a
  nonzerodivisor for `(n : R) ≠ 0`.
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

/-- If `R` has no zero divisors, `[n]_{1 + t}` is a nonzerodivisor of `R⟦t⟧` whenever
`(n : R) ≠ 0`, this being its constant coefficient. -/
theorem isRegular_qInteger_one_add_X [Ring R] [NoZeroDivisors R] {n : ℕ} (hn : (n : R) ≠ 0) :
    IsRegular (QCrys.qInteger (1 + PowerSeries.X : R⟦X⟧) n) :=
  IsRegular.of_ne_zero' fun h ↦ by
    have h0 := congrArg PowerSeries.constantCoeff h
    rw [constantCoeff_qInteger_one_add_X, map_zero] at h0
    exact hn h0

end TauCeti
