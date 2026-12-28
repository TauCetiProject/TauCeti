/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Topology.Spectral.Thomason

/-!
# Thomason pairs on a one-dimensional spectrum

On an irreducible spectrum such as Spec ℤ, the generic point belongs only to the full Thomason
set. If the spectrum is Noetherian and has dimension at most one, every subset avoiding the
generic point is Thomason. This describes all pairs of Thomason sets used to isolate a point
in the Balmer–Favi construction, including pairs where the second set is not contained in
the first.
-/

public section

open Set Topology TopologicalSpace TauCeti

open PrimeSpectrum

variable {R : Type*} [CommSemiring R] [OrderBot (PrimeSpectrum R)]
  [NoetherianSpace (PrimeSpectrum R)]

/-- An irreducible Noetherian spectrum has dimension at most one exactly when its Thomason
sets are the whole space and all sets avoiding the generic point. -/
theorem TauCeti.krullDimLE_one_iff_isOpen_inverseTopology :
    Ring.KrullDimLE 1 R ↔ ∀ s : Set (PrimeSpectrum R),
      IsOpen[inverseTopology (PrimeSpectrum R)] s ↔ s = univ ∨ ⊥ ∉ s := by
  rw [Ring.KrullDimLE, Order.krullDimLE_iff, Nat.cast_one, Order.krullDim_le_one_iff_forall_isMax]
  simp_rw [isOpen_inverseTopology_iff_stableUnderSpecialization]
  constructor
  · intro h s
    constructor
    · intro hs
      by_cases hb : ⊥ ∈ s
      · exact .inl (eq_univ_of_forall fun y ↦
          hs ((le_iff_specializes ⊥ y).mp bot_le) hb)
      · exact .inr hb
    · rintro (rfl | hs) x y hxy hx
      · exact mem_univ _
      · have hmax := h x (fun e ↦ hs (e ▸ hx))
        exact (hmax.eq_of_le ((le_iff_specializes x y).mpr hxy)) ▸ hx
  · intro h x hx
    exact isMax_iff.mpr (stableUnderSpecialization_singleton.mp
      ((h {x}).mpr (.inr (by simpa using Ne.symm hx))))

namespace PrimeSpectrum

/-- The generic point requires the whole spectrum and the complement of the generic point.
For a nongeneric prime, choose any two sets of nongeneric primes with the given prime in the
first only and every other member of the first also in the second. -/
theorem isOpen_inverseTopology_and_isOpen_inverseTopology_and_sdiff_eq_singleton_iff
    [Ring.KrullDimLE 1 R] (x : PrimeSpectrum R)
    (U V : Set (PrimeSpectrum R)) :
    IsOpen[inverseTopology (PrimeSpectrum R)] U ∧
      IsOpen[inverseTopology (PrimeSpectrum R)] V ∧ U \ V = {x} ↔
    (x = ⊥ ∧ U = univ ∧ V = {⊥}ᶜ) ∨
      (⊥ ∉ U ∧ ⊥ ∉ V ∧ x ∈ U ∧ x ∉ V ∧ U ⊆ insert x V) := by
  simp_rw [(krullDimLE_one_iff_isOpen_inverseTopology (R := R)).mp inferInstance]
  constructor
  · rintro ⟨hU, hV, h⟩
    have hx : x ∈ U \ V := h.symm ▸ mem_singleton x
    have hv := hV.resolve_left (fun e ↦ hx.2 (e.symm ▸ mem_univ x))
    by_cases hu : ⊥ ∈ U
    · have e := hU.resolve_right (not_not.mpr hu)
      have ex : x = ⊥ := (mem_singleton_iff.mp (h ▸ mem_sdiff_of_mem hu hv)).symm
      rw [e, ← compl_eq_univ_sdiff, ex] at h
      exact .inl ⟨ex, e, (compl_eq_comm.mp h).symm⟩
    · refine .inr ⟨hu, hv, hx.1, hx.2, ?_⟩
      simpa only [h, singleton_union] using subset_sdiff_union U V
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨hu, hv, hx, hy, h⟩)
    · simp
    · refine ⟨.inr hu, .inr hv, ?_⟩
      ext y
      grind

end PrimeSpectrum
