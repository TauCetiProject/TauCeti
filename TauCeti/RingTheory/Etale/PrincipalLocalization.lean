/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Etale.Locus

/-!
# Étale models over a principal open

If a finitely presented algebra is formally étale after localization at a submonoid,
one denominator suffices to obtain an étale algebra.
-/

public section

namespace Algebra

/-- A finitely presented algebra whose localization is formally étale becomes étale after
inverting one element of the denominator submonoid. -/
theorem exists_etale_away_of_formallyEtale_of_isLocalization
    (A C B : Type*) [CommRing A] [CommRing C] [CommRing B]
    [Algebra A C] [Algebra A B] [Algebra C B] [IsScalarTower A C B]
    [FinitePresentation A C] (T : Submonoid C) [IsLocalization T B]
    [FormallyEtale A B] : ∃ d : T, Etale A (Localization.Away (d : C)) := by
  have hvanish := (formallyEtale_iff A B).mp ‹FormallyEtale A B›
  have hΩ := (IsLocalizedModule.subsingleton_iff T
    (KaehlerDifferential.map A A C B)).mp hvanish.1
  have hH := (IsLocalizedModule.subsingleton_iff T
    (H1Cotangent.map A A C B)).mp hvanish.2
  have hprime (q : PrimeSpectrum C)
      (hq : Disjoint (T : Set C) (q.asIdeal : Set C)) : q ∈ etaleLocus A C := by
    simp only [etaleLocus_eq_compl_support, Set.mem_inter_iff, Set.mem_compl_iff,
      Module.notMem_support_iff']
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨s, hs, hx⟩ := hΩ x
      exact ⟨s, fun h ↦ Set.disjoint_left.mp hq hs h, hx⟩
    · obtain ⟨s, hs, hx⟩ := hH x
      exact ⟨s, fun h ↦ Set.disjoint_left.mp hq hs h, hx⟩
  have hopen : IsOpen (etaleLocus A C) := isOpen_etaleLocus
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hopen.isClosed_compl
  have hmap : I.map (algebraMap C B) = ⊤ := by
    by_contra hproper
    obtain ⟨J, hJ, hIJ⟩ := Ideal.exists_le_maximal _ hproper
    have hlocal := (IsLocalization.isPrime_iff_isPrime_disjoint T B J).mp hJ.isPrime
    let q : PrimeSpectrum C := ⟨J.under C, hlocal.1⟩
    have hq : q ∈ PrimeSpectrum.zeroLocus (I : Set C) :=
      (PrimeSpectrum.mem_zeroLocus _ _).mpr (Ideal.map_le_iff_le_comap.mp hIJ)
    rw [← hI] at hq
    simp only [Set.mem_compl_iff] at hq
    exact hq (hprime q hlocal.2)
  have hone : algebraMap C B (1 : C) ∈ I.map (algebraMap C B) := by simp [hmap]
  obtain ⟨d, hdT, hdI⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff T B I 1).mp hone
  refine ⟨⟨d, hdT⟩, basicOpen_subset_etaleLocus_iff_etale.mp ?_⟩
  intro q hq
  by_contra hn
  have hz : q ∈ PrimeSpectrum.zeroLocus (I : Set C) := by
    rw [← hI]
    simpa only [Set.mem_compl_iff] using hn
  exact (PrimeSpectrum.mem_basicOpen d q).mp hq
    ((PrimeSpectrum.mem_zeroLocus _ _).mp hz (by simpa only [SetLike.mem_coe, mul_one] using hdI))

end Algebra
