/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Scalars of an ideal kill the quotient

For an ideal `I` of a commutative ring `R`, every element of `I` acts by zero on `R ⧸ I`
(`Ideal.Quotient.smul_eq_zero_of_mem`).
-/

public section

namespace Ideal.Quotient

/-- An element of an ideal `I` acts by zero on `R ⧸ I`. -/
theorem smul_eq_zero_of_mem {R : Type*} [CommRing R] {I : Ideal R} {r : R} (hr : r ∈ I)
    (x : R ⧸ I) : r • x = 0 := by
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hr,
    zero_mul]

end Ideal.Quotient
