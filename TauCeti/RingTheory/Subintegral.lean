/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import TauCeti.RingTheory.Spectrum.Prime.Point
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Subintegral ring maps

A subintegral map is integral, induces a bijection on prime spectra and induces an isomorphism
on each residue field. Every field-valued point lifts uniquely along such a map. In particular,
two lifts to a reduced ring agree, since one can test equality in its residue fields.
-/

public section

namespace TauCeti

variable {R S T K : Type*} [CommRing R] [CommRing S] [CommRing T] [Field K]

/-- A subintegral map is integral, bijective on prime spectra and bijective on residue fields. -/
structure IsSubintegral (f : R →+* S) : Prop where
  /-- Every element of the target is integral over the source. -/
  isIntegral : f.IsIntegral
  /-- Every prime of the source has exactly one prime above it. -/
  comap_bijective : Function.Bijective (PrimeSpectrum.comap f)
  /-- The canonical map from the residue field at the contracted prime is bijective. -/
  residueFieldMap_bijective (q : PrimeSpectrum S) :
    Function.Bijective (Ideal.ResidueField.map (q.asIdeal.comap f) q.asIdeal f rfl)

namespace IsSubintegral

variable {f : R →+* S}

/-- A field-valued point extends across a subintegral map. -/
theorem comp_surjective (hf : IsSubintegral f) :
    Function.Surjective (fun l : S →+* K ↦ l.comp f) := by
  intro g
  obtain ⟨p, k, hk⟩ := g.exists_comp_algebraMap_residueField_eq
  obtain ⟨q, rfl⟩ := hf.comap_bijective.2 p
  let e := RingEquiv.ofBijective _ (hf.residueFieldMap_bijective q)
  refine ⟨k.comp (e.symm.toRingHom.comp (algebraMap S q.asIdeal.ResidueField)), ?_⟩
  apply RingHom.ext
  intro x
  have he : e (algebraMap R (q.asIdeal.comap f).ResidueField x) =
      algebraMap S q.asIdeal.ResidueField (f x) :=
    Ideal.ResidueField.map_algebraMap _ _ f rfl x
  exact (congrArg k (e.symm_apply_eq.mpr he.symm)).trans (RingHom.congr_fun hk x)

/-- Two lifts to a field agree. -/
theorem comp_injective_of_field (hf : IsSubintegral f) :
    Function.Injective (fun l : S →+* K ↦ l.comp f) := by
  intro l m h
  obtain ⟨q, a, rfl⟩ := l.exists_comp_algebraMap_residueField_eq
  obtain ⟨p, b, rfl⟩ := m.exists_comp_algebraMap_residueField_eq
  have hp : q = p := by
    apply hf.comap_bijective.1
    ext x
    have vanishes (v : PrimeSpectrum S) (c : v.asIdeal.ResidueField →+* K) :
        x ∈ (PrimeSpectrum.comap f v).asIdeal ↔
          c (algebraMap S v.asIdeal.ResidueField (f x)) = 0 := by
      rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap,
        map_eq_zero_iff c c.injective, Ideal.algebraMap_residueField_eq_zero]
    exact (vanishes q a).trans ((iff_of_eq (congrArg (· = 0) (RingHom.congr_fun h x))).trans
      (vanishes p b).symm)
  subst p
  have hab : a = b := by
    refine RingHom.ext fun z ↦ ?_
    obtain ⟨w, rfl⟩ := (hf.residueFieldMap_bijective q).2 z
    have hc : a.comp (Ideal.ResidueField.map (q.asIdeal.comap f) q.asIdeal f rfl) =
        b.comp (Ideal.ResidueField.map (q.asIdeal.comap f) q.asIdeal f rfl) := by
      refine Ideal.ResidueField.ringHom_ext (RingHom.ext fun x ↦ ?_)
      simp only [RingHom.comp_apply, Ideal.ResidueField.map_algebraMap]
      exact RingHom.congr_fun h x
    exact RingHom.congr_fun hc w
  exact congrArg (·.comp (algebraMap S q.asIdeal.ResidueField)) hab

/-- Two lifts to a reduced ring agree. This covers seminormal targets. -/
theorem comp_injective (hf : IsSubintegral f) [IsReduced T] :
    Function.Injective (fun l : S →+* T ↦ l.comp f) := by
  intro l m h
  apply RingHom.ext
  intro x
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
  refine fun ⦃p⦄ hp ↦ ?_
  have : p.IsPrime := hp
  let k := algebraMap T p.ResidueField
  have he : k.comp l = k.comp m := hf.comp_injective_of_field
    (by simpa only [RingHom.comp_assoc] using congrArg (k.comp ·) h)
  exact Ideal.algebraMap_residueField_eq_zero.mp
    ((map_sub k _ _).trans (sub_eq_zero.mpr (RingHom.congr_fun he x)))

end IsSubintegral

end TauCeti
