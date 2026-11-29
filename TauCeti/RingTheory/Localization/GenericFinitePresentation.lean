/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import TauCeti.RingTheory.Localization.Module
import TauCeti.RingTheory.MvPolynomial.SpanUpToTorsion
import TauCeti.RingTheory.Spectrum.Prime.GenericFreeness

/-!
# Finite presentation near the generic point of a domain

Generic freeness lets us turn a surjection with torsion kernel from a finite-type algebra over a
domain into an isomorphism on a principal open. On such an open, finite type thus upgrades to
finite presentation, which allows properties such as étaleness to spread out from the generic point.
-/

public section

open scoped nonZeroDivisors

namespace AlgHom

/-- A surjection from a finite-type algebra over a domain whose kernel is torsion over the base
becomes an isomorphism after inverting a nonzero base element. -/
theorem exists_bijective_awayMap_of_torsion_ker {R T S : Type*}
    [CommRing R] [IsDomain R] [CommRing T] [Algebra R T] [Algebra.FiniteType R T]
    [CommRing S] [Algebra R S] (π : T →ₐ[R] S) (hπ : Function.Surjective π)
    (htorsion : ∀ t, π t = 0 → ∃ b : R, b ≠ 0 ∧ b • t = 0) :
    ∃ a : R, a ≠ 0 ∧ Function.Bijective (Localization.awayMap π.toRingHom (algebraMap R T a)) := by
  obtain ⟨_, ⟨a, rfl⟩, ha, hfree⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := R)).mem_nhds_iff.mp
      (Module.freeLocus_mem_nhds_bot (A := R) (B := T) T)
  have ha₀ : a ≠ 0 := by simpa using ha
  have hreg := powers_le_nonZeroDivisors_of_noZeroDivisors ha₀
  have : IsDomain (Localization.Away a) := IsLocalization.isDomain_localization hreg
  have : Module.Flat (Localization.Away a) (LocalizedModule.Away a T) := by
    apply Module.flat_of_localized_maximal
    intro m _
    have hm : (⟨m, inferInstance⟩ : PrimeSpectrum (Localization.Away a)) ∈
        Module.freeLocus (Localization.Away a) (LocalizedModule.Away a T) := by
      rw [Module.freeLocus_localization, Set.mem_preimage]
      apply hfree
      exact (PrimeSpectrum.localization_away_comap_range (Localization.Away a) a).le
        (Set.mem_range_self (⟨m, inferInstance⟩ : PrimeSpectrum (Localization.Away a)))
    have := Module.mem_freeLocus.mp hm
    exact (Module.flat_iff_of_isLocalization (Localization.AtPrime m) m.primeCompl _).mp
      inferInstance
  have hker : LinearMap.ker π.toLinearMap ≤ Submodule.torsion R T := by
    intro t ht
    obtain ⟨b, hb, hbt⟩ := htorsion t (LinearMap.mem_ker.mp ht)
    exact (Submodule.mem_torsion_iff _).mpr ⟨⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩, hbt⟩
  have hinj := LocalizedModule.map_injective_of_ker_le_torsion (.powers a) π.toLinearMap hker
  refine ⟨a, ha₀, Localization.awayMap_injective_iff.mpr ?_,
    IsLocalization.Away.mapₐ_surjective_of_surjective (algebraMap R T a) hπ⟩
  intro t ht
  have ht' : π t = 0 := ht
  let l := LocalizedModule.mkLinearMap (.powers a) T
  have hl : l t = 0 := by
    apply (injective_iff_map_eq_zero _).mp hinj
    dsimp only [l]
    rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.map_mk, AlgHom.toLinearMap_apply,
      ht', LocalizedModule.zero_mk]
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff (.powers a) l).mp hl
  exact ⟨n, by simpa only [Submonoid.smul_def, Algebra.smul_def, map_pow] using hn⟩

end AlgHom

namespace TauCeti

/-- A finite-type algebra over a domain becomes finitely presented over the original base after
inverting a nonzero base element. -/
theorem exists_finitePresentation_away_of_finiteType {R S : Type*}
    [CommRing R] [IsDomain R] [CommRing S] [Algebra R S] [Algebra.FiniteType R S] :
    ∃ a : R, a ≠ 0 ∧ Algebra.FinitePresentation R (Localization.Away (algebraMap R S a)) := by
  classical
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType R S)
  let P := MvPolynomial (Fin n) R
  -- View the ideal of relations as a submodule of a free module of rank one.
  let e := LinearEquiv.funUnique Unit P P
  let K : Submodule P P := RingHom.ker φ.toRingHom
  obtain ⟨s, hs, hrel⟩ := (K.comap e.toLinearMap).exists_finset_smul_mem_span_of_isDomain
  let I : Ideal P := Ideal.span (↑(s.image e) : Set P)
  have hI : I ≤ K :=
    Ideal.span_le.mpr (by
      rw [Finset.coe_image]
      exact Set.image_subset_iff.mpr hs)
  let T := P ⧸ I
  let π : T →ₐ[R] S := Ideal.Quotient.liftₐ I φ hI
  have hπmk (x : P) : π (Ideal.Quotient.mk I x) = φ x :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I φ hI) x
  have hπ : Function.Surjective π := by
    intro y
    obtain ⟨x, rfl⟩ := hφ y
    exact ⟨Ideal.Quotient.mk I x, hπmk x⟩
  have : Algebra.FinitePresentation R T := Algebra.FinitePresentation.quotient ⟨s.image e, rfl⟩
  have htorsion (t : T) (ht : π t = 0) : ∃ b : R, b ≠ 0 ∧ b • t = 0 := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective t
    have hx : x ∈ K := RingHom.mem_ker.mpr ((hπmk x).symm.trans ht)
    obtain ⟨b, hb, hbx⟩ := hrel (e.symm x) (by simpa using hx)
    have hm := Submodule.mem_map_of_mem hbx (f := e.toLinearMap)
    rw [Submodule.map_span, ← Finset.coe_image] at hm
    have he : e (b • e.symm x) = b • x := calc
      e (b • e.symm x) = b • e (e.symm x) := rfl
      _ = b • x := by rw [e.apply_symm_apply]
    have hbxI : b • x ∈ I := by
      simpa only [LinearEquiv.coe_coe, he] using hm
    have hz := (Ideal.Quotient.eq_zero_iff_mem).mpr hbxI
    exact ⟨b, nonZeroDivisors.ne_zero hb, by
      simpa only [← Ideal.Quotient.mkₐ_eq_mk R I, map_smul] using hz⟩
  obtain ⟨a, ha₀, hmap⟩ := π.exists_bijective_awayMap_of_torsion_ker hπ htorsion
  refine ⟨a, ha₀, ?_⟩
  rw [← π.commutes a]
  exact Algebra.FinitePresentation.equiv
    (AlgEquiv.ofBijective (IsLocalization.Away.mapₐ _ _ π (algebraMap R T a)) hmap)

end TauCeti
