/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Flat.NonZeroDivisors
public import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Flatness of an open map from a reduced spectrum over a Bezout domain

The pullback of a dense basic open under an open map is dense. On a reduced spectrum
this forces the pullback of the defining element to be a nonzerodivisor.
-/

public section

open PrimeSpectrum

/-- An open map on spectra with reduced source preserves nonzerodivisors on rings. -/
theorem IsOpenMap.algebraMap_mem_nonZeroDivisors
    {R A : Type*} [CommRing R] [CommRing A] [IsReduced A] [Algebra R A]
    (h : IsOpenMap (comap (algebraMap R A))) {r : R} (hr : r ∈ nonZeroDivisors R) :
    algebraMap R A r ∈ nonZeroDivisors A := by
  rw [mem_nonZeroDivisors_iff_right]
  intro z hz
  by_contra hn
  have hZ : (basicOpen z : Set (PrimeSpectrum A)).Nonempty :=
    (basicOpen z).ne_bot_iff_nonempty.mp fun he ↦ hn (((basicOpen_eq_bot_iff z).mp he).eq_zero)
  have hd := (dense_basicOpen_of_mem_nonZeroDivisors hr).preimage h
  obtain ⟨p, hpr, hpz⟩ := hd.exists_mem_open (basicOpen z).isOpen hZ
  simp only [Set.mem_preimage, SetLike.mem_coe, mem_basicOpen, comap_asIdeal,
    Ideal.mem_comap] at hpr hpz
  exact (p.isPrime.mul_mem_iff_mem_or_mem.mp
    (show z * algebraMap R A r ∈ p.asIdeal by
      simpa only [hz] using p.asIdeal.zero_mem)).elim hpz hpr

/-- A reduced algebra over a Bezout domain is flat when its spectrum map is open. -/
theorem Module.Flat.of_isOpenMap_comap_of_isBezout
    {R A : Type*} [CommRing R] [IsDomain R] [IsBezout R] [CommRing A] [IsReduced A]
    [Algebra R A] (h : IsOpenMap (comap (algebraMap R A))) : Module.Flat R A := by
  exact flat_iff_algebraMap_mem_nonZeroDivisors_of_isBezout.mpr fun _ hr ↦
    h.algebraMap_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hr)
