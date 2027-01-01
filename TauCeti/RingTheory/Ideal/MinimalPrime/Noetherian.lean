/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.Spectrum.Prime.Defs
import TauCeti.RingTheory.Ideal.MinimalPrime.Between

/-!
# Finiteness of the generic points of a closed subscheme

If `R ⧸ I` is Noetherian, the ideal `I` of `R` has finitely many minimal primes. Here this is stated
for the points of the prime spectrum, the form in which it makes sums over the components of `V(I)`
finite.

## Main results

* `Ideal.finite_setOf_asIdeal_mem_minimalPrimes`: if `R ⧸ I` is Noetherian, the points of `Spec R`
  whose ideals are minimal over `I` are finite in number.
-/

public section

namespace Ideal

/-- If `R ⧸ I` is Noetherian, for instance if `R` is, the generic points of the irreducible
components of the closed subset `V(I)` of the prime spectrum of `R` are finite in number. -/
theorem finite_setOf_asIdeal_mem_minimalPrimes {R : Type*} [CommRing R] (I : Ideal R)
    [IsNoetherianRing (R ⧸ I)] : {q : PrimeSpectrum R | q.asIdeal ∈ I.minimalPrimes}.Finite :=
  (finite_minimalPrimes_of_isNoetherianRing_quotient (le_refl I)).preimage
    fun _ _ _ _ ↦ PrimeSpectrum.ext

end Ideal
