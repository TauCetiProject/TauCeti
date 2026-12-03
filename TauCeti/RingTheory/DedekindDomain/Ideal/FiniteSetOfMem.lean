/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Height-one primes containing a nonzero element

A nonzero element `x` of a Dedekind domain lies in only finitely many height-one primes
(`TauCeti.finite_setOf_mem_asIdeal`): they are the prime factors of the nonzero principal ideal
`(x)`, which are finite in number by `Ideal.finite_factors`.
-/

public section

open IsDedekindDomain

namespace TauCeti

/-- A nonzero element of a Dedekind domain lies in only finitely many height-one primes. -/
theorem finite_setOf_mem_asIdeal {R : Type*} [CommRing R] [IsDedekindDomain R] {x : R}
    (hx : x ≠ 0) : {v : HeightOneSpectrum R | x ∈ v.asIdeal}.Finite := by
  simpa only [← Ideal.dvd_span_singleton] using
    Ideal.finite_factors (by rwa [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])

end TauCeti
