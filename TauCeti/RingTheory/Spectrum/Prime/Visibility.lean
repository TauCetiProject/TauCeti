/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Topology.Spectral.Visibility

/-!
# Visibility on the prime spectrum

A prime is visible if it is the radical of a finitely generated ideal. For weak visibility
it suffices, and is necessary, that it be minimal over such an ideal. Geometrically the
second test allows other irreducible components of the same zero locus.

## References

* P. Balmer and G. Favi, *Generalized tensor idempotents and the telescope conjecture*,
  Proc. Lond. Math. Soc. 102 (2011), Definition 7.9 (visibility).
* T. Barthel, D. Heard and B. Sanders, *Stratification in tensor triangular geometry with
  applications to spectral Mackey functors*, Camb. J. Math. 11 (2023), Definition 2.1
  (weak visibility).
-/

public section

open Topology TopologicalSpace TauCeti

namespace PrimeSpectrum

variable {R : Type*} [CommSemiring R] (p : PrimeSpectrum R)

/-- Visibility in the sense of Balmer–Favi amounts to finite generation up to radical. -/
theorem isOpen_closure_singleton_inverseTopology_iff :
    IsOpen[inverseTopology (PrimeSpectrum R)] (closure {p}) ↔
      ∃ I : Ideal R, I.FG ∧ I.radical = p.asIdeal := by
  rw [TauCeti.isOpen_closure_singleton_inverseTopology_iff, closure_singleton]
  have ho := (isClosed_zeroLocus (p.asIdeal : Set R)).isOpen_compl
  refine (and_iff_left ho).symm.trans (isCompact_isOpen_iff_ideal.trans ?_)
  simp only [compl_inj_iff, zeroLocus_eq_iff, p.isPrime.isRadical.radical]

/-- A prime is weakly visible exactly when it is minimal over a finitely generated ideal. -/
theorem isLocallyClosed_singleton_inverseTopology_iff :
    @IsLocallyClosed _ (inverseTopology (PrimeSpectrum R)) {p} ↔
      ∃ I : Ideal R, I.FG ∧ p.asIdeal ∈ I.minimalPrimes := by
  rw [TauCeti.isLocallyClosed_singleton_inverseTopology_iff]
  constructor
  · rintro ⟨U, ho, hc, hp, h⟩
    obtain ⟨I, hI, rfl⟩ := isCompact_isOpen_iff_ideal.mp ⟨hc, ho⟩
    simp only [Set.mem_compl_iff, mem_zeroLocus, SetLike.coe_subset_coe, not_not] at hp
    refine ⟨I, hI, ⟨p.isPrime, hp⟩, ?_⟩
    intro J hJ hle
    let q : PrimeSpectrum R := ⟨J, hJ.1⟩
    have he : q = p := by
      by_contra hne
      have hqp := (asIdeal_le_asIdeal q p).mp hle
      apply h q ((le_iff_specializes q p).mp hqp) hne
      rw [mem_zeroLocus, SetLike.coe_subset_coe]
      exact hJ.2
    exact (asIdeal_le_asIdeal p q).mpr he.ge
  · rintro ⟨I, hI, hp⟩
    obtain ⟨hc, ho⟩ := isCompact_isOpen_iff_ideal.mpr ⟨I, hI, rfl⟩
    refine ⟨_, ho, hc, ?_, ?_⟩
    · simpa only [Set.mem_compl_iff, mem_zeroLocus, SetLike.coe_subset_coe, not_not] using hp.1.2
    intro q hq hne hI'
    have hle := (le_iff_specializes q p).mpr hq
    rw [mem_zeroLocus, SetLike.coe_subset_coe] at hI'
    have hpq := hp.2 ⟨q.isPrime, hI'⟩ ((asIdeal_le_asIdeal q p).mpr hle)
    exact hne (le_antisymm hle ((asIdeal_le_asIdeal p q).mp hpq))

end PrimeSpectrum
