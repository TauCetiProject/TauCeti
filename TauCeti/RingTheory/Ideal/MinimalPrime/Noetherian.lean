/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.Spectrum.Prime.Defs
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-!
# Finiteness of the generic points of a closed subscheme

An ideal `I` of a Noetherian ring has finitely many minimal primes. Here this is stated for the
points of the prime spectrum, the form in which it makes sums over the components of `V(I)` finite.

## Main results

* `Ideal.finite_setOf_asIdeal_mem_minimalPrimes`: the points of `Spec R` whose ideals are minimal
  over `I` are finite in number.
-/

public section

namespace Ideal

/-- In a Noetherian ring, the generic points of the irreducible components of the closed subset
`V(I)` of the prime spectrum are finite in number. -/
theorem finite_setOf_asIdeal_mem_minimalPrimes {R : Type*} [CommSemiring R] [IsNoetherianRing R]
    (I : Ideal R) : {q : PrimeSpectrum R | q.asIdeal ∈ I.minimalPrimes}.Finite :=
  (I.finite_minimalPrimes_of_isNoetherianRing R).preimage fun _ _ _ _ ↦ PrimeSpectrum.ext

end Ideal
