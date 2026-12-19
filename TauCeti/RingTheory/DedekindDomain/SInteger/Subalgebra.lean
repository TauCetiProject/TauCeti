/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.SInteger.Basic

/-!
# Enlarging the coefficient ring of an integral model

For sets of primes `S ⊆ T`, the inclusion of the `S`-integers into the `T`-integers makes
the latter a subalgebra of the fraction field over the former. This lets us take points of
a model over the `S`-integers with values in the `T`-integers.
-/

public section

open IsDedekindDomain

namespace Set

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] {S T : Set (HeightOneSpectrum R)}

/-- The `T`-integers as a subalgebra of `K` over the `S`-integers for `S ⊆ T`. -/
noncomputable def integerSubalgebra (h : S ⊆ T) : Subalgebra (S.integer K) K where
  toSubsemiring := (T.integer K).toSubsemiring
  algebraMap_mem' x := integer_mono K h x.property

/-- Extending the base ring leaves the membership test for the `T`-integers unchanged. -/
@[simp]
theorem mem_integerSubalgebra (h : S ⊆ T) {x : K} :
    x ∈ integerSubalgebra K h ↔ x ∈ T.integer K :=
  Iff.rfl

end Set
