/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Maximal.Defs
public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.Localization.AtPrime.FractionRing
import Mathlib.RingTheory.Ideal.Height

/-!
# Recovering local overrings from an intersection

For a domain of dimension at most one, choose an overring of each local ring in the fraction
field. A fraction in the overring at `p` which belongs to all but finitely many of the other
overrings can be moved into their intersection by a multiplier outside `p`. In particular, over
a semilocal domain, localization at `p` recovers the given overring.

This generalizes the denominator argument of `le_localizationAt_iInf` in
`GromovWitten/Algebra/TameFactorization.lean` (GromovWitten contributors, Apache 2.0).
-/

public section

open scoped nonZeroDivisors

namespace TauCeti

open _root_.IsLocalRing

private theorem exists_pow_smul_isInteger {A K : Type*} [CommRing A] [IsLocalRing A]
    [CommRing K] [Algebra A K] [IsFractionRing A K]
    (hd : ringKrullDim A ≤ 1) {t : A} (ht : t ∈ maximalIdeal A) (x : K) :
    ∃ n : ℕ, IsLocalization.IsInteger A (t ^ n • x) := by
  obtain ⟨d, hdx⟩ := IsLocalization.exists_integer_multiple A⁰ x
  have hr : t ∈ (Ideal.span {(d : A)}).radical := by
    -- A regular denominator belongs to no minimal prime.
    rw [Ideal.radical_eq_sInf]
    refine Submodule.mem_sInf.mpr fun q ⟨hle, hq⟩ ↦ ?_
    rcases Ring.krullDimLE_one_iff.mp (Ring.krullDimLE_iff.mpr hd) q hq with hmin | hmax
    · exact (notMem_nonZeroDivisors_of_mem_mem_minimalPrimes
        (hle (Ideal.mem_span_singleton_self _)) hmin d.property).elim
    · rwa [eq_maximalIdeal hmax]
  obtain ⟨n, hn⟩ := hr
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hn
  refine ⟨n, ?_⟩
  rw [← ha, mul_smul]
  exact IsLocalization.isInteger_smul hdx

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
    have ht' : algebraMap R A t ∈ maximalIdeal A := (mem_maximalIdeal _).mpr fun hu ↦
      (IsLocalization.AtPrime.isUnit_to_map_iff A m.asIdeal t).mp hu ht
    obtain ⟨n, y, hy⟩ := exists_pow_smul_isInteger hd ht' x
    refine ⟨t ^ n, pow_mem (show t ∈ p.asIdeal.primeCompl from htp) n, ?_⟩
    rw [← IsScalarTower.algebraMap_smul A, map_pow, ← hy]
    exact (C m).algebraMap_mem y
  -- Only exceptional places contribute factors, so finiteness of the spectrum is unnecessary.
  choose! s hs hmem using h
  let r := ∏ m ∈ hfin.toFinset, s m
  have hr : r ∈ p.asIdeal.primeCompl :=
    prod_mem fun m hm ↦ hs m (hfin.mem_toFinset.mp hm)
  refine ⟨r, hr, Algebra.mem_iInf.mpr fun m ↦ ?_⟩
  by_cases hm : x ∈ C m
  · exact ((C m).restrictScalars R).smul_mem hm r
  obtain ⟨a, ha⟩ := Finset.dvd_prod_of_mem s (hfin.mem_toFinset.mpr hm)
  rw [show r = s m * a from ha, mul_comm, mul_smul]
  exact ((C m).restrictScalars R).smul_mem (hmem m hm) a

end TauCeti
