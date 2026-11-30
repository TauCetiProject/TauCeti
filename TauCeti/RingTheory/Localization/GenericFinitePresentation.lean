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

Over a domain, a finite-type algebra becomes finitely presented on a nonempty principal open.
This allows properties such as étaleness to spread out from the generic point. The
finite-presentation result applies the isomorphism criterion for surjections with torsion kernel
to a finitely presented cover. The criterion uses
`Module.exists_flat_localizedModule_away_of_finiteType`, a consequence of generic freeness.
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
  obtain ⟨a, ha₀, hflat⟩ :=
    Module.exists_flat_localizedModule_away_of_finiteType (A := R) (B := T) T
  have hreg := powers_le_nonZeroDivisors_of_noZeroDivisors ha₀
  have : IsDomain (Localization.Away a) := IsLocalization.isDomain_localization hreg
  have hker : LinearMap.ker π.toLinearMap ≤ Submodule.torsion R T := by
    intro t ht
    obtain ⟨b, hb, hbt⟩ := htorsion t (LinearMap.mem_ker.mp ht)
    exact (Submodule.mem_torsion_iff _).mpr ⟨⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩, hbt⟩
  have hinj := LocalizedModule.map_injective_of_ker_le_torsion (.powers a) π.toLinearMap hker
  refine ⟨a, ha₀, ?_, ?_⟩
  · let Tₐ := Localization.Away (algebraMap R T a)
    let Sₐ := Localization.Away (π (algebraMap R T a))
    have : IsLocalization (Algebra.algebraMapSubmonoid S (.powers a)) Sₐ := by
      rw [Algebra.algebraMapSubmonoid_powers, ← π.commutes a]
      infer_instance
    let lT := (IsScalarTower.toAlgHom R T Tₐ).toLinearMap
    let lS := (IsScalarTower.toAlgHom R S Sₐ).toLinearMap
    have h := (IsLocalizedModule.map_injective_iff_localizedModuleMap_injective lT lS).mpr hinj
    apply IsLocalization.injective_of_map_algebraMap_zero (M := .powers (algebraMap R T a))
    intro t ht
    apply (injective_iff_map_eq_zero _).mp h
    have hlT : lT t = algebraMap T Tₐ t := IsScalarTower.toAlgHom_apply R T Tₐ t
    rw [← hlT, IsLocalizedModule.map_apply]
    simpa only [lS, AlgHom.toLinearMap_apply, IsScalarTower.toAlgHom_apply, AlgHom.coe_toRingHom,
      Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq] using! ht
  · have hsurj : Function.Surjective (Localization.awayMapₐ π (algebraMap R T a)) :=
      IsLocalization.Away.mapₐ_surjective_of_surjective _ hπ
    simpa only [Function.Surjective, IsLocalization.Away.mapₐ_apply, Localization.awayMap]
      using! hsurj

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
  have hIker (x : P) (hx : x ∈ I) : φ x = 0 :=
    RingHom.mem_ker.mp (hI hx)
  let T := P ⧸ I
  let π : T →ₐ[R] S := Ideal.Quotient.liftₐ I φ hIker
  have hcoe : (π : T → S) = Ideal.Quotient.lift I φ.toRingHom hIker :=
    funext (Ideal.Quotient.liftₐ_apply I φ hIker)
  have hπ : Function.Surjective π := by
    rw [hcoe]
    exact Ideal.Quotient.lift_surjective_of_surjective I hIker hφ
  have : Algebra.FinitePresentation R T := Algebra.FinitePresentation.quotient ⟨s.image e, rfl⟩
  have htorsion (t : T) (ht : π t = 0) : ∃ b : R, b ≠ 0 ∧ b • t = 0 := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective t
    have hx : x ∈ K := RingHom.mem_ker.mpr (by
      rw [hcoe, Ideal.Quotient.lift_mk] at ht
      exact ht)
    have hxe : e.symm x ∈ K.comap e.toLinearMap := by
      rw [Submodule.mem_comap, LinearEquiv.coe_coe, e.apply_symm_apply]
      exact hx
    obtain ⟨b, hb, hbx⟩ := hrel (e.symm x) hxe
    have hm := Submodule.mem_map_of_mem hbx (f := e.toLinearMap)
    rw [Submodule.map_span, ← Finset.coe_image] at hm
    have he : e (b • e.symm x) = b • x := by
      rw [← LinearEquiv.coe_coe, LinearMap.map_smul_of_tower,
        LinearEquiv.coe_coe, e.apply_symm_apply]
    have hbxI : b • x ∈ I := by
      simpa only [LinearEquiv.coe_coe, he] using hm
    have hz := (Ideal.Quotient.eq_zero_iff_mem).mpr hbxI
    exact ⟨b, nonZeroDivisors.ne_zero hb, by
      simpa only [← Ideal.Quotient.mkₐ_eq_mk R I, map_smul] using hz⟩
  obtain ⟨a, ha₀, hmap⟩ := π.exists_bijective_awayMap_of_torsion_ker hπ htorsion
  refine ⟨a, ha₀, ?_⟩
  rw [← π.commutes a]
  exact Algebra.FinitePresentation.equiv
    (AlgEquiv.ofBijective (IsLocalization.Away.mapₐ _ _ π (algebraMap R T a)) (by
      simpa only [Function.Bijective, Function.Injective, Function.Surjective,
        IsLocalization.Away.mapₐ_apply, Localization.awayMap] using! hmap))

end TauCeti
