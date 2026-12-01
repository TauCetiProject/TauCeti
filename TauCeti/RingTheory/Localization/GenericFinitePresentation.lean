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
import TauCeti.RingTheory.Localization.Away.Basic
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
    ∃ a : R, a ≠ 0 ∧ Function.Bijective (Localization.awayMapₐ π (algebraMap R T a)) := by
  obtain ⟨a, ha₀, hflat⟩ :=
    Module.exists_flat_localizedModule_away_of_finiteType (A := R) (B := T) T
  have hreg := powers_le_nonZeroDivisors_of_noZeroDivisors ha₀
  have : IsDomain (Localization.Away a) := IsLocalization.isDomain_localization hreg
  have hker : LinearMap.ker π.toLinearMap ≤ Submodule.torsion R T := by
    intro t ht
    obtain ⟨b, hb, hbt⟩ := htorsion t (LinearMap.mem_ker.mp ht)
    exact (Submodule.mem_torsion_iff _).mpr ⟨⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩, hbt⟩
  have hinj := LocalizedModule.map_injective_of_ker_le_torsion (.powers a) π.toLinearMap hker
  refine ⟨a, ha₀, ?_, IsLocalization.Away.mapₐ_surjective_of_surjective _ hπ⟩
  let Tₐ := Localization.Away (algebraMap R T a)
  let Sₐ := Localization.Away (π (algebraMap R T a))
  have : IsLocalization (Algebra.algebraMapSubmonoid S (.powers a)) Sₐ := by
    rw [Algebra.algebraMapSubmonoid_powers, ← π.commutes a]
    infer_instance
  let lT := (IsScalarTower.toAlgHom R T Tₐ).toLinearMap
  let lS := (IsScalarTower.toAlgHom R S Sₐ).toLinearMap
  let q := IsLocalization.Away.mapₐ Tₐ Sₐ π (algebraMap R T a)
  have hmap : IsLocalizedModule.map (.powers a) lT lS π.toLinearMap = q.toLinearMap := by
    apply IsLocalizedModule.linearMap_ext (.powers a) lT lS
    rw [IsLocalizedModule.map_comp]
    refine LinearMap.ext fun t ↦ ?_
    simp [q, lT, lS]
  have h := (IsLocalizedModule.map_injective_iff_localizedModuleMap_injective lT lS).mpr hinj
  rw [hmap] at h
  simpa only [AlgHom.coe_toLinearMap, q, Localization.awayMapₐ] using h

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
  let K : Ideal P := RingHom.ker φ.toRingHom
  obtain ⟨s, hs, hrel⟩ := K.exists_finset_smul_mem_span_of_isDomain
  let I : Ideal P := Ideal.span (s : Set P)
  have hI : I ≤ K := Ideal.span_le.mpr hs
  have hIker (x : P) (hx : x ∈ I) : φ x = 0 :=
    RingHom.mem_ker.mp (hI hx)
  let T := P ⧸ I
  let π : T →ₐ[R] S := Ideal.Quotient.liftₐ I φ hIker
  have hcoe : (π : T → S) = Ideal.Quotient.lift I φ.toRingHom hIker :=
    funext (Ideal.Quotient.liftₐ_apply I φ hIker)
  have hπ : Function.Surjective π := by
    rw [hcoe]
    exact Ideal.Quotient.lift_surjective_of_surjective I hIker hφ
  have : Algebra.FinitePresentation R T := Algebra.FinitePresentation.quotient ⟨s, rfl⟩
  have htorsion (t : T) (ht : π t = 0) : ∃ b : R, b ≠ 0 ∧ b • t = 0 := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective t
    have hx : x ∈ K := RingHom.mem_ker.mpr (by
      rw [hcoe, Ideal.Quotient.lift_mk] at ht
      exact ht)
    obtain ⟨b, hb, hbxI⟩ := hrel x hx
    have hz : Ideal.Quotient.mk I (b • x) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hbxI
    exact ⟨b, hb, by simpa only [← Ideal.Quotient.mkₐ_eq_mk R I, map_smul] using hz⟩
  obtain ⟨a, ha₀, hmap⟩ := π.exists_bijective_awayMap_of_torsion_ker hπ htorsion
  refine ⟨a, ha₀, ?_⟩
  rw [← π.commutes a]
  exact Algebra.FinitePresentation.equiv (AlgEquiv.ofBijective _ hmap)

end TauCeti
