/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Topology.Spectral.Visibility

/-!
# Visibility on the prime spectrum

A prime is visible when finitely many equations cut out its closure. For weak visibility
it suffices that its closure be one irreducible component of the common zero locus.
The two criteria below express this distinction using radicals and minimal primes.
-/

public section

open TauCeti Topology

namespace PrimeSpectrum

variable {R : Type*} [CommSemiring R] (p : PrimeSpectrum R)

/-- A prime is visible precisely when it is the radical of a finitely generated ideal. -/
theorem isOpen_closure_singleton_inverseTopology_iff_exists_fg_radical :
    IsOpen[inverseTopology (PrimeSpectrum R)] (closure {p}) ↔
      ∃ I : Ideal R, I.FG ∧ I.radical = p.asIdeal := by
  rw [isOpen_closure_singleton_inverseTopology_iff, closure_singleton]
  constructor
  · intro hc
    obtain ⟨I, hI, he⟩ := isCompact_isOpen_iff_ideal.mp
      ⟨hc, (isClosed_zeroLocus _).isOpen_compl⟩
    refine ⟨I, hI, ?_⟩
    rw [← vanishingIdeal_zeroLocus_eq_radical, compl_injective he,
      vanishingIdeal_zeroLocus_eq_radical, p.isPrime.radical]
  · rintro ⟨I, hI, he⟩
    exact (isCompact_isOpen_iff_ideal.mpr ⟨I, hI, by rw [← he, zeroLocus_radical]⟩).1

/-- A prime is weakly visible precisely when it is minimal over a finitely generated ideal. -/
theorem isLocallyClosed_singleton_inverseTopology_iff_exists_fg_isMinimalPrime :
    @IsLocallyClosed _ (inverseTopology (PrimeSpectrum R)) {p} ↔
      ∃ I : Ideal R, I.FG ∧ I.IsMinimalPrime p.asIdeal := by
  rw [isLocallyClosed_singleton_inverseTopology_iff]
  constructor
  · rintro ⟨U, ho, hc, hp, hgen⟩
    obtain ⟨I, hI, rfl⟩ := isCompact_isOpen_iff_ideal.mp ⟨hc, ho⟩
    refine ⟨I, hI, ⟨p.isPrime, not_not.mp hp⟩, ?_⟩
    rintro J ⟨hJ, hIJ⟩ hJp
    let q : PrimeSpectrum R := ⟨J, hJ⟩
    have he : q = p := by
      by_contra hne
      exact hgen q ((le_iff_specializes q p).mp hJp) hne hIJ
    exact (asIdeal_le_asIdeal p q).mpr he.ge
  · rintro ⟨I, hI, hp⟩
    obtain ⟨hc, ho⟩ := isCompact_isOpen_iff_ideal.mpr ⟨I, hI, rfl⟩
    refine ⟨_, ho, hc, fun h ↦ h hp.le, ?_⟩
    intro q hq hne hIq
    have hle := (le_iff_specializes q p).mpr hq
    exact hne (le_antisymm hle (hp.2 ⟨q.isPrime, hIq⟩ hle))

end PrimeSpectrum
