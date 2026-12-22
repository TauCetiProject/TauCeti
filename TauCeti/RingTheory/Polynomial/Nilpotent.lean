/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Nilpotent

/-!
# Nilpotent polynomials

Over any semiring, `IsNilpotent.C_mul_X` gives nilpotence of `C x * X` when
`x` is nilpotent. This gives the generator of a polynomial exponential path.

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

open Polynomial

/-- Multiplication by the indeterminate preserves nilpotence of a constant. -/
theorem IsNilpotent.C_mul_X {R : Type*} [Semiring R] {x : R} (hx : IsNilpotent x) :
    IsNilpotent (C x * X) := by
  simpa only [pow_one] using isNilpotent_C_mul_pow_X_of_isNilpotent 1 hx
