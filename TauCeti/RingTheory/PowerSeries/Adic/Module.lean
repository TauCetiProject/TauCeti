/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# The variable acting on modules over a power series ring

Let `S` be a commutative algebra over a commutative ring `A`. A module over `S⟦X⟧` is also a module
over `A⟦X⟧`, and the variable `X` of `A⟦X⟧` acts on it as the variable of `S⟦X⟧`. Over `S⟦X⟧`,
finite projective modules are `X`-adically complete and `X` is regular on flat modules. These are
stated for the variable of the smaller ring `A⟦X⟧`, as is needed when `X` is a deformation parameter
of the base.

## Main results

* `PowerSeries.isAdicComplete_span_X_of_finite_projective`: finite projective modules over `S⟦X⟧`
  are `X`-adically complete.
* `PowerSeries.isSMulRegular_X_of_flat`: `X` is regular on flat modules over `S⟦X⟧`.
-/

public section

namespace PowerSeries

variable (A S : Type*) [CommRing A] [CommRing S] [Algebra A S] (M : Type*) [AddCommGroup M]
  [Module A⟦X⟧ M] [Module S⟦X⟧ M] [IsScalarTower A⟦X⟧ S⟦X⟧ M]

/-- A finite projective module over `S⟦X⟧` is adically complete for the variable `X` of `A⟦X⟧`,
where `S` is an `A`-algebra. -/
theorem isAdicComplete_span_X_of_finite_projective [Module.Finite S⟦X⟧ M]
    [Module.Projective S⟦X⟧ M] : IsAdicComplete (Ideal.span {(X : A⟦X⟧)}) M := by
  rw [← IsAdicComplete.span_algebraMap_iff (S := S⟦X⟧), algebraMap_X]
  exact .of_finite_projective _ M

/-- The variable `X` of `A⟦X⟧` is regular on every flat module over `S⟦X⟧`, where `S` is an
`A`-algebra. -/
theorem isSMulRegular_X_of_flat [Module.Flat S⟦X⟧ M] : IsSMulRegular M (X : A⟦X⟧) := by
  have h : IsSMulRegular M (X : S⟦X⟧) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors MvPowerSeries.X_mem_nonZeroDivisors
  rwa [← algebraMap_X (A := A), isSMulRegular_algebraMap_iff] at h

end PowerSeries
