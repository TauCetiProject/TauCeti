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
import Mathlib.RingTheory.MvPolynomial.Localization
import TauCeti.RingTheory.Localization.Finiteness
import TauCeti.RingTheory.Spectrum.Prime.GenericFreeness

/-!
# Finite presentation near the generic point of a domain

A surjection from a finite-type algebra over a domain whose kernel is torsion over the base becomes
bijective after inverting one nonzero base element. This follows from generic freeness of the source
algebra. Applying it to a polynomial quotient with finitely many relations gives finite
presentation of any finite-type algebra after inverting a nonzero base element.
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
  let l := LocalizedModule.mkLinearMap (Submonoid.powers a) T
  refine ⟨a, ha₀, Localization.awayMap_injective_iff.mpr ?_,
    Localization.awayMap_surjective_iff.mpr ?_⟩
  · intro t ht
    obtain ⟨b, hb, hbt⟩ := htorsion t ht
    have hb' : algebraMap R (Localization.Away a) b ≠ 0 := by
      simpa only [map_zero] using (IsLocalization.injective (Localization.Away a)
        hreg).ne hb
    have hl : l t = 0 := by
      apply (Module.IsTorsionFree.isSMulRegular (isRegular_iff_ne_zero.mpr hb'))
      dsimp only
      rw [algebraMap_smul, ← l.map_smul, hbt, map_zero, smul_zero]
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_iff_exists (.powers a) l).mp
      (hl.trans l.map_zero.symm)
    exact ⟨n, by simpa only [Submonoid.smul_def, smul_zero, Algebra.smul_def, map_pow] using hn⟩
  · intro y
    obtain ⟨x, rfl⟩ := hπ y
    exact ⟨x, 0, by simp⟩

end AlgHom

namespace TauCeti

/-- A finite-type algebra over a domain becomes finitely presented over the original base after
inverting a nonzero base element. Choose finitely many relations generating the kernel up to base
torsion, and apply generic freeness to the algebra defined by those relations. -/
theorem exists_finitePresentation_away_of_finiteType {R S : Type*}
    [CommRing R] [IsDomain R] [CommRing S] [Algebra R S] [Algebra.FiniteType R S] :
    ∃ a : R, a ≠ 0 ∧ Algebra.FinitePresentation R (Localization.Away (algebraMap R S a)) := by
  classical
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType R S)
  let P := MvPolynomial (Fin n) R
  let K := FractionRing R
  let Pₖ := MvPolynomial (Fin n) K
  let M := (R⁰).map (MvPolynomial.C (σ := Fin n))
  let : Algebra P Pₖ := MvPolynomial.algebraMvPolynomial
  let j : P →ₗ[P] Pₖ := Algebra.linearMap P Pₖ
  have hj : Function.Injective j :=
    MvPolynomial.map_injective _ (IsFractionRing.injective R K)
  have : IsLocalization M Pₖ := MvPolynomial.isLocalization ..
  obtain ⟨s, hs, hrel⟩ := Submodule.exists_finset_smul_mem_span_of_fg_span_image (f := j) hj M
    (N := RingHom.ker φ.toRingHom) (IsNoetherian.noetherian (R := Pₖ) _)
  let I : Ideal P := Ideal.span (s : Set P)
  let T := P ⧸ I
  let π : T →ₐ[R] S := Ideal.Quotient.liftₐ I φ (Ideal.span_le.mpr hs)
  have hπ : Function.Surjective π := fun y ↦
    let ⟨x, hx⟩ := hφ y
    ⟨Ideal.Quotient.mk I x, hx⟩
  have : Algebra.FinitePresentation R T := Algebra.FinitePresentation.quotient ⟨s, rfl⟩
  have htorsion (t : T) (ht : π t = 0) : ∃ b : R, b ≠ 0 ∧ b • t = 0 := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨_, ⟨b, hb, rfl⟩, hx⟩ := hrel x ht
    refine ⟨b, nonZeroDivisors.ne_zero hb, ?_⟩
    rw [← Ideal.Quotient.mkₐ_eq_mk R I, ← map_smul, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    exact hx
  obtain ⟨a, ha₀, hmap⟩ := π.exists_bijective_awayMap_of_torsion_ker hπ htorsion
  let a' := algebraMap R T a
  have hfp : ((algebraMap T (Localization.Away a')).comp (algebraMap R T)).FinitePresentation :=
    (RingHom.finitePresentation_algebraMap.mpr (IsLocalization.Away.finitePresentation a')).comp
      (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  have ha' : π a' = algebraMap R S a := π.commutes a
  refine ⟨a, ha₀, ?_⟩
  rw [← ha']
  apply RingHom.finitePresentation_algebraMap.mp
  have hπmap : π.toRingHom.comp (algebraMap R T) = algebraMap R S := π.comp_algebraMap
  have hcomm : (Localization.awayMap π.toRingHom a').comp (algebraMap T (Localization.Away a')) =
      (algebraMap S _).comp π.toRingHom := IsLocalization.map_comp _
  have hcomp : (Localization.awayMap π.toRingHom a').comp
      ((algebraMap T (Localization.Away a')).comp (algebraMap R T)) =
      algebraMap R (Localization.Away (π.toRingHom a')) := by
    rw [← RingHom.comp_assoc, hcomm, RingHom.comp_assoc, hπmap,
      IsScalarTower.algebraMap_eq R S (Localization.Away (π.toRingHom a'))]
  exact hcomp ▸ (RingHom.FinitePresentation.of_bijective hmap).comp hfp

end TauCeti
