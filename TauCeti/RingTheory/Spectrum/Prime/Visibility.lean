/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Topology.Spectral.Visibility

/-!
# Visibility in the prime spectrum

Thomason sets are opens of the inverse topology. For the closure of a prime to be Thomason,
the prime must be cut out up to radical by finitely many equations. To isolate the prime by
a difference of Thomason sets, it suffices that the prime be minimal over such equations.
-/

public section

open TauCeti Topology

namespace PrimeSpectrum

variable {R : Type*} [CommSemiring R] (p : PrimeSpectrum R)

/-- A prime is visible exactly when it is the radical of a finitely generated ideal. -/
theorem isOpen_closure_singleton_inverseTopology_iff :
    IsOpen[inverseTopology (PrimeSpectrum R)] (closure {p}) ↔
      ∃ I : Ideal R, I.FG ∧ I.radical = p.asIdeal := by
  rw [TauCeti.isOpen_closure_singleton_inverseTopology_iff, closure_singleton]
  constructor
  · intro hc
    obtain ⟨I, hI, he⟩ := isCompact_isOpen_iff_ideal.mp
      ⟨hc, (isClosed_zeroLocus _).isOpen_compl⟩
    refine ⟨I, hI, ?_⟩
    rw [← vanishingIdeal_zeroLocus_eq_radical, compl_injective he,
      vanishingIdeal_zeroLocus_eq_radical, p.isPrime.radical]
  · rintro ⟨I, hI, he⟩
    exact (isCompact_isOpen_iff_ideal.mpr ⟨I, hI, by rw [← he, zeroLocus_radical]⟩).1

/-- A prime is weakly visible exactly when it is minimal over a finitely generated ideal. -/
theorem isLocallyClosed_singleton_inverseTopology_iff :
    @IsLocallyClosed _ (inverseTopology (PrimeSpectrum R)) {p} ↔
      ∃ I : Ideal R, I.FG ∧ p.asIdeal ∈ I.minimalPrimes := by
  rw [TauCeti.isLocallyClosed_singleton_inverseTopology_iff]
  constructor
  · rintro ⟨U, ho, hc, hp, hgen⟩
    obtain ⟨I, hI, rfl⟩ := isCompact_isOpen_iff_ideal.mp ⟨hc, ho⟩
    refine ⟨I, hI, ⟨p.isPrime, not_not.mp hp⟩, ?_⟩
    intro J hJ hle
    let q : PrimeSpectrum R := ⟨J, hJ.1⟩
    have he : q = p := by
      by_contra hne
      exact hgen q ((le_iff_specializes q p).mp hle) hne hJ.2
    exact show p ≤ q from he.ge
  · rintro ⟨I, hI, hp⟩
    obtain ⟨hc, ho⟩ := (isCompact_isOpen_iff_ideal (s := (zeroLocus I)ᶜ)).mpr ⟨I, hI, rfl⟩
    refine ⟨_, ho, hc, fun h ↦ h hp.1.2, ?_⟩
    intro q hq hne hmem
    have hle := (le_iff_specializes q p).mpr hq
    exact hne (le_antisymm hle (hp.2 ⟨q.isPrime, hmem⟩ hle))

end PrimeSpectrum
