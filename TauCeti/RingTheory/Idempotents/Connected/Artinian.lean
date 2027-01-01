/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Noetherian.Nilpotent
import TauCeti.RingTheory.Ideal.PowerStabilization
import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Artinian rings with connected prime spectrum

In a commutative Artinian ring some power of every ideal is idempotent. So if the prime spectrum is
connected, every proper ideal is nilpotent. In particular, a homomorphism from a commutative
Artinian ring to a ring with connected prime spectrum has nilpotent kernel exactly when the prime
spectrum of the source is connected too. Applied to the counit of a finite commutative bialgebra
over a field, this says that a finite group scheme is infinitesimal exactly when it is connected.

## Main declarations

* `Ideal.isNilpotent_of_ne_top`: a proper ideal of a commutative Artinian ring with connected prime
  spectrum is nilpotent.
* `RingHom.isNilpotent_ker_iff_connectedSpace_primeSpectrum`: the criterion for homomorphisms.
-/

public section

variable {A B : Type*} [CommRing A] [IsArtinianRing A] [CommRing B]

/-- A proper ideal of a commutative Artinian ring with preconnected prime spectrum is nilpotent. -/
theorem Ideal.isNilpotent_of_ne_top [PreconnectedSpace (PrimeSpectrum A)] {I : Ideal A}
    (hI : I ≠ ⊤) : IsNilpotent I := by
  obtain ⟨n, hn⟩ := I.exists_isIdempotentElem_pow
  exact ⟨n + 2, Ideal.eq_bot_of_isIdempotentElem_of_ne_top (IsNoetherian.noetherian _) hn
    (ne_top_of_le_ne_top hI (Ideal.pow_le_self (by omega)))⟩

/-- A homomorphism from a commutative Artinian ring to a ring with connected prime spectrum has
nilpotent kernel exactly when the prime spectrum of the source is connected. -/
theorem RingHom.isNilpotent_ker_iff_connectedSpace_primeSpectrum [ConnectedSpace (PrimeSpectrum B)]
    (f : A →+* B) : IsNilpotent (RingHom.ker f) ↔ ConnectedSpace (PrimeSpectrum A) := by
  refine ⟨fun h ↦ f.connectedSpace_primeSpectrum_of_ker_le_nilradical
    ((Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian _)).mp h), fun _ ↦ ?_⟩
  have := TauCeti.nontrivial_of_connectedSpace_primeSpectrum (R := B)
  exact Ideal.isNilpotent_of_ne_top (RingHom.ker_ne_top f)
