/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Non-zero-divisors of power series

A natural number that is a nonzerodivisor on a ring `R` is a nonzerodivisor on `R⟦X⟧`: this is
the constant-coefficient criterion `MvPowerSeries.mem_nonZeroDivisors_of_constantCoeff` applied
to a constant.

## Main results

* `PowerSeries.isRegular_natCast`: if `(n : R)` is regular, so is `(n : R⟦X⟧)`.
-/

public section

open scoped PowerSeries

namespace PowerSeries

/-- If the natural number `n` is a nonzerodivisor on `R`, it is a nonzerodivisor on `R⟦X⟧`. -/
theorem isRegular_natCast {R : Type*} [Ring R] {n : ℕ} (h : IsRegular (n : R)) :
    IsRegular (n : R⟦X⟧) :=
  isRegular_iff_mem_nonZeroDivisors.mpr <| MvPowerSeries.mem_nonZeroDivisors_of_constantCoeff <|
    by rwa [map_natCast, ← isRegular_iff_mem_nonZeroDivisors]

end PowerSeries
