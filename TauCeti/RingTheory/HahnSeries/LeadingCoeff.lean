/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HahnSeries.Multiplication

/-!
# The leading coefficient of Hahn series as a multiplicative map

Over a semiring without zero divisors and a linearly ordered cancellative exponent monoid, the
leading coefficient of a Hahn series is multiplicative (`HahnSeries.leadingCoeff_mul`), sends `1`
to `1` and `0` to `0`. This file packages it as a monoid-with-zero hom
`HahnSeries.leadingCoeffHom : R⟦Γ⟧ →*₀ R`, the analogue of `Polynomial.leadingCoeffHom`. On units
it yields the leading coefficient of a unit as a unit of `R` (via `Units.map`), which is the
"value at `0` of the unit part" of a Laurent series used by specialization maps.
-/

public section

namespace HahnSeries

variable {Γ R : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]
  [Semiring R] [NoZeroDivisors R]

/-- The leading coefficient of a Hahn series, as a monoid-with-zero hom `R⟦Γ⟧ →*₀ R`. -/
noncomputable def leadingCoeffHom : R⟦Γ⟧ →*₀ R where
  toFun := leadingCoeff
  map_zero' := leadingCoeff_zero
  map_one' := leadingCoeff_one
  map_mul' x y := leadingCoeff_mul x y

@[simp]
theorem leadingCoeffHom_apply (x : R⟦Γ⟧) : leadingCoeffHom x = x.leadingCoeff :=
  (rfl)

end HahnSeries
