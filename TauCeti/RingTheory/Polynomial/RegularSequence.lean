/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.RegularSequence

/-!
# The variable of a polynomial ring as a regular sequence

Over a nontrivial commutative ring `R`, the one-element list `[X]` is a regular sequence in
`R[X]` (`Polynomial.isRegular_singleton_X`): `X` is a nonzerodivisor, and it is not a unit, so
`R[X] ⧸ (X)` is nonzero.
-/

public section

namespace Polynomial

open RingTheory.Sequence

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- `[X]` is a regular sequence in `R[X]`: `X` is a nonzerodivisor and not a unit. -/
theorem isRegular_singleton_X : IsRegular R[X] [(X : R[X])] := by
  rw [isRegular_iff, isWeaklyRegular_singleton_iff]
  refine ⟨isRegular_X.left, ?_⟩
  rw [Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id, Ne, eq_comm,
    Submodule.restrictScalars_eq_top_iff, Ideal.ofList_singleton, Ideal.span_singleton_eq_top]
  exact not_isUnit_X

end Polynomial
