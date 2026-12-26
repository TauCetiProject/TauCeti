/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.TorsionFree
public import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Flatness of an open map from a reduced spectrum

Over a domain whose localizations at maximal ideals are valuation rings, torsion-free
modules are flat. Openness on spectra gives torsion-freeness by
`IsOpenMap.algebraMap_mem_nonZeroDivisors`.
-/

public section

open PrimeSpectrum

/-- A reduced algebra with open spectrum map is flat over a domain whose localizations
at maximal ideals are valuation rings. -/
theorem Module.Flat.of_isOpenMap_comap_of_valuationRing_localization_isMaximal
    {R A : Type*} [CommRing R] [IsDomain R] [CommRing A] [IsReduced A] [Algebra R A]
    (hR : ∀ (P : Ideal R) [P.IsMaximal], ValuationRing (Localization P.primeCompl))
    (h : IsOpenMap (comap (algebraMap R A))) : Module.Flat R A := by
  rw [flat_iff_torsion_eq_bot_of_valuationRing_localization_isMaximal hR, Submodule.eq_bot_iff]
  rintro a ⟨⟨r, hr⟩, hra⟩
  rw [Submonoid.smul_def, Algebra.smul_def] at hra
  exact (h.algebraMap_mem_nonZeroDivisors hr).1 a hra
