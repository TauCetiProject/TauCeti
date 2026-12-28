/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.Localization.AtPrime.FractionRing
import Mathlib.RingTheory.Ideal.Height
import TauCeti.Algebra.Module.Lattice.Family

/-!
# Clearing denominators into an intersection of local overrings

For a domain of dimension at most one, choose an overring of each local ring in the fraction
field. A fraction in the overring at `p` which belongs to all but finitely many of the other
overrings can be moved into their intersection by a multiplier outside `p`.

This generalizes the denominator argument of `le_localizationAt_iInf` in
`GromovWitten/Algebra/TameFactorization.lean` (GromovWitten contributors, Apache 2.0).
-/

public section

open scoped nonZeroDivisors

namespace TauCeti

/-- A fraction belonging to the overring at `p` can be put in all the local overrings
simultaneously by a single multiplier outside `p`. It suffices that the
fraction is absent from only finitely many overrings, as holds over a semilocal domain. -/
theorem exists_notMem_smul_mem_iInf_of_mem_overring {R K : Type*} [CommRing R] [IsDomain R]
    [Ring.KrullDimLE 1 R] [CommRing K] [Algebra R K] [IsFractionRing R K]
    (C : ∀ m : MaximalSpectrum R, Subalgebra (Localization.AtPrime m.asIdeal) K)
    (p : MaximalSpectrum R) {x : K} (hx : x ∈ C p) (hfin : {m | x ∉ C m}.Finite) :
    ∃ s : R, s ∉ p.asIdeal ∧ s • x ∈ ⨅ m, (C m).restrictScalars R := by
  let : Ring.DimensionLEOne R := ⟨fun {P} h hp ↦
    Ring.krullDimLE_one_iff_of_noZeroDivisors.mp inferInstance P h hp⟩
  let B (m : MaximalSpectrum R) := ((C m).restrictScalars R).toSubmodule
  have hsat (m : MaximalSpectrum R) (y : K) :
      y ∈ Submodule.saturation m.asIdeal.primeCompl (B m) ↔ y ∈ C m := by
    rw [Submodule.mem_saturation_iff]
    constructor
    · rintro ⟨r, hr, h⟩
      apply ((C m).toSubmodule.smul_mem_iff_of_isUnit
        (IsLocalization.map_units (Localization.AtPrime m.asIdeal) ⟨r, hr⟩)).mp
      rw [IsScalarTower.algebraMap_smul]
      exact h
    · exact fun h ↦ ⟨1, one_mem _, by simpa [B] using h⟩
  have hcolon (m : MaximalSpectrum R) : (B m).colon {x} ≠ ⊥ := by
    obtain ⟨d, y, hy⟩ := IsLocalization.exists_integer_multiple R⁰ x
    have hd : (d : R) ∈ (B m).colon {x} := by
      rw [Submodule.mem_colon_singleton, ← hy, IsScalarTower.algebraMap_apply R
        (Localization.AtPrime m.asIdeal) K]
      exact (C m).algebraMap_mem _
    intro he
    rw [he] at hd
    exact nonZeroDivisors.ne_zero d.property hd
  have hf : {m | x ∉ Submodule.saturation m.asIdeal.primeCompl (B m)}.Finite :=
    hfin.subset fun m hm ↦ fun h ↦ hm ((hsat m x).mpr h)
  obtain ⟨s, hs, h⟩ := Submodule.mem_saturation_iff.mp <|
    Submodule.mem_saturation_iInf_saturation_primeCompl_of_finite
    B x hcolon hf p ((hsat p x).mpr hx)
  exact ⟨s, Ideal.mem_primeCompl_iff.mp hs, Algebra.mem_iInf.mpr fun m ↦
    (hsat m _).mp ((Submodule.mem_iInf _).mp h m)⟩

end TauCeti
