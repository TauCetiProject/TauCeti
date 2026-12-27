/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Spectrum.Prime.Point

/-!
# Subintegral ring maps

A subintegral map is integral, induces a bijection on prime spectra and induces an isomorphism
on each residue field. Every field-valued point lifts uniquely along such a map. In particular,
two lifts to a reduced ring agree, since one can test equality in its residue fields.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory II*, Lemma 1.4.5.
* The Stacks Project, Tag 0CND.
-/

public section

namespace RingHom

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

variable {f : R →+* S}
  (hr : ∀ q : PrimeSpectrum S, Function.Surjective
    (Ideal.ResidueField.map (q.asIdeal.comap f) q.asIdeal f rfl))

include hr

/-- A point lifts when the spectrum map and all residue-field maps are surjective. -/
theorem comp_surjective_of_comap_surjective (hs : Function.Surjective (PrimeSpectrum.comap f)) :
    Function.Surjective (fun l : S →+* K ↦ l.comp f) := by
  intro g
  obtain ⟨p, k, hk⟩ := g.exists_comp_algebraMap_residueField_eq
  obtain ⟨q, rfl⟩ := hs p
  let r := Ideal.ResidueField.map (q.asIdeal.comap f) q.asIdeal f rfl
  let e := RingEquiv.ofBijective r ⟨r.injective, hr q⟩
  refine ⟨k.comp (e.symm.toRingHom.comp (algebraMap S q.asIdeal.ResidueField)), ?_⟩
  apply RingHom.ext
  intro x
  have he : e (algebraMap R (q.asIdeal.comap f).ResidueField x) =
      algebraMap S q.asIdeal.ResidueField (f x) :=
    Ideal.ResidueField.map_algebraMap _ _ f rfl x
  exact (congrArg k (e.symm_apply_eq.mpr he.symm)).trans (RingHom.congr_fun hk x)

/-- Two lifts to a field agree. -/
private theorem comp_injective_of_field (hi : Function.Injective (PrimeSpectrum.comap f)) :
    Function.Injective (fun l : S →+* K ↦ l.comp f) := by
  intro l m h
  obtain ⟨q, a, rfl⟩ := l.exists_comp_algebraMap_residueField_eq
  obtain ⟨p, b, rfl⟩ := m.exists_comp_algebraMap_residueField_eq
  have hp : q = p := by
    apply hi
    apply PrimeSpectrum.ext
    have hk := congrArg RingHom.ker h
    rw [← RingHom.comap_ker (a.comp _) f, ← RingHom.comap_ker (b.comp _) f,
      RingHom.ker_comp_of_injective _ a.injective, RingHom.ker_comp_of_injective _ b.injective,
      Ideal.ker_algebraMap_residueField, Ideal.ker_algebraMap_residueField] at hk
    exact hk
  subst p
  have hab : a = b := by
    apply (RingHom.cancel_right (hr q)).mp
    refine Ideal.ResidueField.ringHom_ext (RingHom.ext fun x ↦ ?_)
    simp only [RingHom.comp_apply, Ideal.ResidueField.map_algebraMap]
    exact RingHom.congr_fun h x
  exact congrArg (·.comp (algebraMap S q.asIdeal.ResidueField)) hab

/-- Two lifts to a reduced ring agree. This covers seminormal targets. -/
theorem comp_injective_of_comap_injective (hi : Function.Injective (PrimeSpectrum.comap f))
    [IsReduced T] :
    Function.Injective (fun l : S →+* T ↦ l.comp f) := by
  intro l m h
  apply RingHom.ext
  intro x
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  refine nilpotent_iff_mem_prime.mpr fun p hp ↦ ?_
  have : p.IsPrime := hp
  let k := algebraMap T p.ResidueField
  have he : k.comp l = k.comp m := comp_injective_of_field hr hi
    (by simpa only [RingHom.comp_assoc] using congrArg (k.comp ·) h)
  exact Ideal.algebraMap_residueField_eq_zero.mp
    ((map_sub k _ _).trans (sub_eq_zero.mpr (RingHom.congr_fun he x)))

omit hr

namespace IsSubintegral

/-- A field-valued point extends across a subintegral map. -/
theorem comp_surjective (hf : f.IsSubintegral) :
    Function.Surjective (fun l : S →+* K ↦ l.comp f) :=
  comp_surjective_of_comap_surjective (fun q ↦ (hf.residueFieldMap_bijective q).2)
    hf.comap_bijective.2

/-- Two lifts along a subintegral map to a reduced ring agree. -/
theorem comp_injective (hf : f.IsSubintegral) [IsReduced T] :
    Function.Injective (fun l : S →+* T ↦ l.comp f) :=
  comp_injective_of_comap_injective (fun q ↦ (hf.residueFieldMap_bijective q).2)
    hf.comap_bijective.1

end IsSubintegral

end RingHom
