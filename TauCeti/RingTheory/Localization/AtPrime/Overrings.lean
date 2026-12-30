/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.Localization.AtPrime.FractionRing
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
    constructor
    · intro hy
      obtain ⟨r, hr, h⟩ := Submodule.mem_saturation_iff.mp hy
      exact (IsLocalization.smul_mem_iff (S := m.asIdeal.primeCompl) (s := ⟨r, hr⟩)
        (N' := (C m).toSubmodule)).mp h
    · intro h
      change y ∈ B m at h
      exact Submodule.mem_saturation_of_mem (P := B m) (M := m.asIdeal.primeCompl) h
  have hcolon (m : MaximalSpectrum R) : (B m).colon {x} ≠ ⊥ := by
    obtain ⟨d, y, hy⟩ := IsLocalization.exists_integer_multiple R⁰ x
    refine ((B m).colon {x}).ne_bot_iff.mpr ⟨d, ?_, nonZeroDivisors.ne_zero d.property⟩
    rw [Submodule.mem_colon_singleton, ← hy]
    exact ((C m).restrictScalars R).algebraMap_mem y
  have hf : {m | x ∉ Submodule.saturation m.asIdeal.primeCompl (B m)}.Finite :=
    hfin.subset fun m hm ↦ fun h ↦ hm ((hsat m x).mpr h)
  have hxInf : x ∈ Submodule.saturation p.asIdeal.primeCompl
      (⨅ m, Submodule.saturation m.asIdeal.primeCompl (B m)) := by
    apply (Submodule.mem_saturation_iInf_iff_of_finite (M := p.asIdeal.primeCompl)
      (P := fun m ↦ Submodule.saturation m.asIdeal.primeCompl (B m)) (x := x) hf).2
    intro m
    by_cases hpm : p = m
    · subst m
      exact Submodule.mem_saturation_of_mem ((hsat p x).mpr hx)
    · obtain ⟨a, ha, b, hb, hab⟩ := Ideal.exists_mul_mem_of_isPrime_of_ne_of_ne_bot
        (fun e ↦ hpm (MaximalSpectrum.ext e)) (hcolon m)
      refine Submodule.mem_saturation_iff.mpr ⟨a, ha, ?_⟩
      refine Submodule.mem_saturation_iff.mpr ⟨b, hb, ?_⟩
      rw [← mul_smul, mul_comm]
      exact Submodule.mem_colon_singleton.mp hab
  obtain ⟨s, hs, h⟩ := Submodule.mem_saturation_iff.mp hxInf
  exact ⟨s, Ideal.mem_primeCompl_iff.mp hs, Algebra.mem_iInf.mpr fun m ↦
    (hsat m _).mp ((Submodule.mem_iInf _).mp h m)⟩

end TauCeti
