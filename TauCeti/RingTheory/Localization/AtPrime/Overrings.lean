/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.Localization.AtPrime.FractionRing
import Mathlib.RingTheory.Ideal.Height
import TauCeti.RingTheory.KrullDimension.LocalRing

/-!
# Clearing denominators into an intersection of local overrings

For a domain of dimension at most one, choose an overring of each local ring in the fraction
field. A fraction in the overring at `p` which belongs to all but finitely many of the other
overrings can be moved into their intersection by a multiplier outside `p`.

This generalizes the denominator argument of `le_localizationAt_iInf` in
`GromovWitten/Algebra/TameFactorization.lean` (GromovWitten contributors, Apache 2.0).
-/

public section

namespace TauCeti

/-- A fraction belonging to the overring at `p` can be put in all the local overrings
simultaneously by a single multiplier outside `p`. It suffices that the
fraction is absent from only finitely many overrings, as holds over a semilocal domain. -/
theorem exists_notMem_smul_mem_iInf_of_mem_overring {R K : Type*} [CommRing R] [IsDomain R]
    [Ring.KrullDimLE 1 R] [CommRing K] [Algebra R K] [IsFractionRing R K]
    (C : ∀ m : MaximalSpectrum R, Subalgebra (Localization.AtPrime m.asIdeal) K)
    (p : MaximalSpectrum R) {x : K} (hx : x ∈ C p) (hfin : {m | x ∉ C m}.Finite) :
    ∃ s : R, s ∉ p.asIdeal ∧ s • x ∈ ⨅ m, (C m).restrictScalars R := by
  classical
  -- Clear the fraction at each exceptional place using a power of an element outside `p`.
  have h (m : MaximalSpectrum R) (hm : x ∉ C m) :
      ∃ s ∈ p.asIdeal.primeCompl, s • x ∈ C m := by
    have hmp : m ≠ p := fun e ↦ hm (e.symm ▸ hx)
    have hle : ¬m.asIdeal ≤ p.asIdeal := fun e ↦
      hmp (MaximalSpectrum.ext (m.isMaximal.eq_of_le p.isMaximal.ne_top e))
    obtain ⟨t, ht, htp⟩ := Set.not_subset.mp hle
    let A := Localization.AtPrime m.asIdeal
    have hd : ringKrullDim A ≤ 1 := by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height m.asIdeal A]
      exact (m.asIdeal.height_le_ringKrullDim_of_ne_top m.isMaximal.ne_top).trans
        (Ring.krullDimLE_iff.mp inferInstance)
    have ht' := (IsLocalization.AtPrime.to_map_mem_maximal_iff A m.asIdeal t).mpr ht
    obtain ⟨n, y, hy⟩ := exists_pow_smul_isInteger hd ht' x
    refine ⟨t ^ n, pow_mem (Ideal.mem_primeCompl_iff.mpr htp) n, ?_⟩
    rw [← IsScalarTower.algebraMap_smul A, map_pow, ← hy]
    exact (C m).algebraMap_mem y
  -- Only exceptional places contribute factors, so finiteness of the spectrum is unnecessary.
  choose! s hs hmem using h
  have hr : ∏ m ∈ hfin.toFinset, s m ∈ p.asIdeal.primeCompl :=
    prod_mem fun m hm ↦ hs m (hfin.mem_toFinset.mp hm)
  refine ⟨_, Ideal.mem_primeCompl_iff.mp hr, Algebra.mem_iInf.mpr fun m ↦ ?_⟩
  by_cases hm : x ∈ C m
  · exact ((C m).restrictScalars R).smul_mem hm _
  obtain ⟨a, ha⟩ := Finset.dvd_prod_of_mem s (hfin.mem_toFinset.mpr hm)
  rw [ha, mul_comm, mul_smul]
  exact ((C m).restrictScalars R).smul_mem (hmem m hm) a

end TauCeti
