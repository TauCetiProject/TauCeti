/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Topology.Spectral.Visibility

/-!
# Visibility on an affine spectrum

A finitely generated ideal cuts out a closed set with quasi-compact complement.
For visibility this set must be the entire closure of the point. For weak visibility
the point need only be generic for one irreducible component of the set.
-/

public section

open TauCeti Topology

namespace PrimeSpectrum

variable {R : Type*} [CommSemiring R] (p : PrimeSpectrum R)

/-- A prime is visible precisely when it is the radical of a finitely generated ideal. -/
theorem isOpen_closure_singleton_inverseTopology_iff :
    IsOpen[inverseTopology (PrimeSpectrum R)] (closure {p}) ↔
      ∃ I : Ideal R, I.FG ∧ I.radical = p.asIdeal := by
  rw [TauCeti.isOpen_closure_singleton_inverseTopology_iff, closure_singleton,
    ← and_iff_left (a := IsCompact (zeroLocus (p.asIdeal : Set R))ᶜ)
      (isClosed_zeroLocus (p.asIdeal : Set R)).isOpen_compl, isCompact_isOpen_iff_ideal]
  refine exists_congr fun I ↦ and_congr_right fun _ ↦ ?_
  rw [compl_inj_iff]
  constructor
  · intro h
    rw [← vanishingIdeal_zeroLocus_eq_radical, h, vanishingIdeal_zeroLocus_eq_radical,
      p.isPrime.radical]
  · intro h
    rw [← h, zeroLocus_radical]

/-- A prime is weakly visible precisely when it is minimal over a finitely generated ideal. -/
theorem isLocallyClosed_singleton_inverseTopology_iff :
    @IsLocallyClosed _ (inverseTopology (PrimeSpectrum R)) {p} ↔
      ∃ I : Ideal R, I.FG ∧ I.IsMinimalPrime p.asIdeal := by
  rw [TauCeti.isLocallyClosed_singleton_inverseTopology_iff]
  constructor
  · rintro ⟨U, ho, hc, hp, hgen⟩
    obtain ⟨I, hI, rfl⟩ := isCompact_isOpen_iff_ideal.mp ⟨hc, ho⟩
    refine ⟨I, hI, ⟨p.isPrime, not_not.mp hp⟩, ?_⟩
    rintro J ⟨hJ, hIJ⟩ hJp
    let q : PrimeSpectrum R := ⟨J, hJ⟩
    have e : q = p := by
      by_contra h
      exact hgen q ((le_iff_specializes q p).mp hJp) h hIJ
    exact (show p ≤ q from e.ge)
  · rintro ⟨I, hI, hp⟩
    obtain ⟨hc, ho⟩ := isCompact_isOpen_iff_ideal.mpr ⟨I, hI, rfl⟩
    refine ⟨_, ho, hc, fun h ↦ h hp.le, ?_⟩
    intro q hqp hne hIq
    have h : q ≤ p := (le_iff_specializes q p).mpr hqp
    exact hne (h.antisymm (hp.2 ⟨q.isPrime, hIq⟩ h))

end PrimeSpectrum
