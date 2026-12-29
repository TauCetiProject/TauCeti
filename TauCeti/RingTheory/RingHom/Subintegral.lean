/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Spectrum.Prime.Point
import TauCeti.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Subintegral ring maps

A subintegral map is integral, induces a bijection on prime spectra and induces an isomorphism
on each residue field. Every field-valued point lifts uniquely along such a map. In particular,
two lifts to a reduced ring agree, since one can test equality in its residue fields.

`RingHom.IsSubintegral.of_bijective` and `RingHom.IsSubintegral.comp` give the bijective and
composition cases. For a subintegral map, `RingHom.IsSubintegral.comp_left_surjective` gives
existence for fields and `RingHom.IsSubintegral.comp_left_injective` gives uniqueness for
reduced rings.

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

namespace IsSubintegral

/-- A bijective ring map is subintegral. -/
theorem of_bijective (hf : Function.Bijective f) : f.IsSubintegral where
  isIntegral := RingHom.isIntegral_of_surjective (f := f) hf.2
  comap_bijective := (PrimeSpectrum.comapEquiv (RingEquiv.ofBijective f hf)).symm.bijective
  residueFieldMap_bijective q :=
    (RingHom.surjectiveOnStalks_of_surjective hf.2).residueFieldMap_bijective _ q.asIdeal rfl

/-- A composite of subintegral maps is subintegral. -/
theorem comp {g : S →+* T} (hg : g.IsSubintegral) (hf : f.IsSubintegral) :
    (g.comp f).IsSubintegral where
  isIntegral := RingHom.IsIntegral.trans (f := f) (g := g) hf.isIntegral hg.isIntegral
  comap_bijective := by
    rw [PrimeSpectrum.comap_comp]
    exact hf.comap_bijective.comp hg.comap_bijective
  residueFieldMap_bijective q := by
    rw [← Ideal.ResidueField.map_comp_map (q.asIdeal.comap (g.comp f))
      (q.asIdeal.comap g) q.asIdeal f g (by rw [Ideal.comap_comap]) rfl]
    exact (hg.residueFieldMap_bijective q).comp (hf.residueFieldMap_bijective
      (PrimeSpectrum.comap g q))

/-- A field-valued point extends across a subintegral map. -/
theorem comp_left_surjective (hf : f.IsSubintegral) :
    Function.Surjective (fun l : S →+* K ↦ l.comp f) :=
  comp_left_surjective_of_comap_surjective (fun q ↦ (hf.residueFieldMap_bijective q).2)
    hf.comap_bijective.2

/-- Two lifts along a subintegral map to a reduced ring agree. -/
theorem comp_left_injective (hf : f.IsSubintegral) [IsReduced T] :
    Function.Injective (fun l : S →+* T ↦ l.comp f) := by
  refine comp_left_injective_of_comap_injective (fun q ↦ ?_) hf.comap_bijective.1
  let := (Ideal.ResidueField.map (q.asIdeal.comap f) q.asIdeal f rfl).toAlgebra
  have hs := (hf.residueFieldMap_bijective q).2
  exact ⟨⟨RingHom.isIntegral_of_surjective (f := _) hs⟩, fun x _ ↦ hs x⟩

end IsSubintegral

end RingHom
