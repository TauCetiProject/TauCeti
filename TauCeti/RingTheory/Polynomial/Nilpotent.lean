/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Nilpotent

/-!
# Polynomial rings over reduced rings are reduced

A polynomial over a commutative ring is nilpotent exactly when all of its coefficients are
(`Polynomial.isNilpotent_iff`). So the polynomial ring over a reduced commutative ring is reduced
(`Polynomial.instIsReduced`).
-/

public section

namespace Polynomial

/-- **The polynomial ring over a reduced ring is reduced.** Every coefficient of a nilpotent
polynomial is nilpotent, hence zero. -/
instance instIsReduced {R : Type*} [CommRing R] [IsReduced R] : IsReduced R[X] :=
  ⟨fun _ hp ↦ by
    ext n
    simpa using (Polynomial.isNilpotent_iff.mp hp n).eq_zero⟩

end Polynomial
