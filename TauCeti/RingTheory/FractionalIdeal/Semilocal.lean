/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FractionalIdeal.Basic
public import Mathlib.RingTheory.Spectrum.Maximal.Defs
public import TauCeti.RingTheory.Localization.AtPrime.FractionRing
import TauCeti.Algebra.Module.Submodule.LocalGlobal

/-!
# Intersecting local fractional ideals over a semilocal domain

For each maximal ideal of a semilocal domain, take a fractional ideal of the corresponding
local ring inside the common fraction field. Their intersection has a single denominator
over the original ring (`TauCeti.isFractional_iInf_restrictScalars`).

This generalizes the common denominator step of `isOverring_iInf` in
`GromovWitten/Algebra/TameFactorization.lean` (GromovWitten contributors, Apache 2.0).
For finite local overrings, the intersection is therefore module-finite over a Noetherian
base by finite generation of fractional ideals.
-/

public section

open scoped nonZeroDivisors

/-- The intersection of fractional ideals of the local rings at all maximal ideals of a
semilocal domain is fractional over the base. The local ideals can be chosen independently. -/
theorem TauCeti.isFractional_iInf_restrictScalars {R K : Type*} [CommRing R] [IsDomain R]
    [Finite (MaximalSpectrum R)] [CommRing K] [Algebra R K] [IsFractionRing R K]
    (I : ∀ m : MaximalSpectrum R, FractionalIdeal (Localization.AtPrime m.asIdeal)⁰ K) :
    IsFractional R⁰ (⨅ m, (I m).coeToSubmodule.restrictScalars R) := by
  classical
  let := Fintype.ofFinite (MaximalSpectrum R)
  -- The numerator of a local denominator still clears the entire local ideal.
  have hden (m : MaximalSpectrum R) : ∃ d ∈ R⁰, ∀ x ∈ I m,
      IsLocalization.IsInteger (Localization.AtPrime m.asIdeal) (d • x) := by
    obtain ⟨a, ha, h⟩ := (I m).isFractional
    obtain ⟨s, d, hd⟩ := IsLocalization.exists_integer_multiple m.asIdeal.primeCompl a
    rw [Algebra.smul_def] at hd
    refine ⟨d, ?_, fun x hx ↦ ?_⟩
    · rw [mem_nonZeroDivisors_iff_ne_zero]
      intro e
      rw [e, map_zero] at hd
      exact nonZeroDivisors.ne_zero ha
        ((IsLocalization.map_units (Localization.AtPrime m.asIdeal) s).mul_right_eq_zero.mp hd.symm)
    · rw [← IsScalarTower.algebraMap_smul (Localization.AtPrime m.asIdeal) d x, hd,
        mul_smul]
      exact IsLocalization.isInteger_smul (h x hx)
  choose d hd h using hden
  refine ⟨∏ m, d m, prod_mem fun m _ ↦ hd m, fun x hx ↦ ?_⟩
  apply RingHom.mem_rangeS.mpr
  apply Submodule.mem_of_forall_maximal_exists_smul_mem (Algebra.linearMap R K).range
  intro p hp
  let m : MaximalSpectrum R := ⟨p, hp⟩
  obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ m)
  rw [hr, mul_comm, mul_smul]
  rw [Submodule.mem_iInf] at hx
  obtain ⟨y, hy⟩ := h m x (hx m)
  obtain ⟨s, b, hb⟩ := IsLocalization.exists_integer_multiple p.primeCompl y
  refine ⟨s, s.property, ?_⟩
  rw [smul_comm, ← hy]
  apply Submodule.smul_mem
  refine ⟨b, ?_⟩
  rw [Algebra.linearMap_apply, IsScalarTower.algebraMap_apply R (Localization.AtPrime p) K, hb,
    Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]
