/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Regular.RegularSequence

import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Regular sequences of power series that begin with the variable

Let `R` be a commutative ring. Since `R⟦X⟧ ⧸ (X)` is `R`, a sequence `X, f₁, …, fₙ` in `R⟦X⟧` is
weakly regular if and only if the constant coefficients of `f₁, …, fₙ` form a weakly regular
sequence in `R` (`PowerSeries.isWeaklyRegular_X_cons_iff`). For example, `(X, p)` is a weakly
regular pair in `ℤ_p⟦X⟧`.
-/

public section

namespace PowerSeries

open RingTheory.Sequence

variable {R : Type*} [CommRing R]

/-- The sequence `X, f₁, …, fₙ` is weakly regular in `R⟦X⟧` if and only if the constant coefficients
of `f₁, …, fₙ` form a weakly regular sequence in `R`. -/
theorem isWeaklyRegular_X_cons_iff {rs : List R⟦X⟧} :
    IsWeaklyRegular R⟦X⟧ (X :: rs) ↔ IsWeaklyRegular R (rs.map constantCoeff) := by
  have hX : IsSMulRegular R⟦X⟧ (X : R⟦X⟧) := X_mul_injective
  let e := (quotientSpanXAlgEquiv R R).toRingEquiv
  have := RingHomInvPair.of_ringEquiv e
  have := RingHomInvPair.of_ringEquiv_symm e
  rw [TauCeti.isWeaklyRegular_cons_iff_isWeaklyRegular_quotient, and_iff_right hX,
    e.toSemilinearEquiv.isWeaklyRegular_congr']
  simp [e, Function.comp_def]

end PowerSeries
