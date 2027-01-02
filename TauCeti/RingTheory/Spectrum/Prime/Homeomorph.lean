/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph

/-!
# Homeomorphisms of prime spectra from surjections with nil kernel

The prime spectrum of a commutative ring does not change, as a topological space, if the ring is
divided by an ideal consisting of nilpotent elements, for example by its nilradical. This file
states this for a surjective ring homomorphism.

## Main declarations

* `PrimeSpectrum.isHomeomorph_comap_of_surjective_of_ker_le_nilradical`: a surjective homomorphism
  of commutative rings whose kernel lies in the nilradical induces a homeomorphism of prime spectra.
-/

public section

namespace PrimeSpectrum

/-- A surjective homomorphism of commutative rings whose kernel is contained in the nilradical
induces a homeomorphism of prime spectra. -/
theorem isHomeomorph_comap_of_surjective_of_ker_le_nilradical {R S : Type*} [CommRing R]
    [CommRing S] {f : R →+* S} (hf : Function.Surjective f) (hker : RingHom.ker f ≤ nilradical R) :
    IsHomeomorph (comap f) :=
  isHomeomorph_comap f (fun x ↦ ⟨1, one_pos, RingHom.mem_range.mpr (hf (x ^ 1))⟩) hker

end PrimeSpectrum
