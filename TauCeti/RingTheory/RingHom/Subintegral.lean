/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Spectrum.Prime.Point
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import TauCeti.RingTheory.Ideal.Quotient.Radical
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

For a surjection with nil kernel, `RingHom.IsSubintegral.of_surjective_of_ker_le_nilradical`
gives subintegrality. For a surjective subintegral map and a reduced target,
`RingHom.IsSubintegral.comp_left_bijective_of_surjective` gives unique lifting.
`Ideal.Quotient.isSubintegral_mk_nilradical` specializes the criterion to reduction.

## References

* The Stacks Project, Tag 0EUR, for reduction in seminormalization.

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

/-- A surjective ring map with nil kernel is subintegral. -/
theorem of_surjective_of_ker_le_nilradical (hf : Function.Surjective f)
    (hker : RingHom.ker f ≤ nilradical R) : f.IsSubintegral where
  isIntegral := RingHom.isIntegral_of_surjective (f := f) hf
  comap_bijective := (PrimeSpectrum.isHomeomorph_comap f
    (fun x ↦ ⟨1, one_pos, RingHom.mem_range.mpr (hf (x ^ 1))⟩) hker).bijective
  residueFieldMap_bijective q :=
    (RingHom.surjectiveOnStalks_of_surjective hf).residueFieldMap_bijective _ q.asIdeal rfl

/-- A bijective ring map is subintegral. -/
theorem of_bijective (hf : Function.Bijective f) : f.IsSubintegral :=
  of_surjective_of_ker_le_nilradical hf.2 (by
    rw [(RingHom.injective_iff_ker_eq_bot f).mp hf.1]
    exact bot_le)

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

/-- A subintegral map can be cancelled on the left of a subintegral composite.
A monic equation after applying the second map has nilpotent value before applying it,
so a power of the polynomial gives an integral equation. -/
theorem of_comp {g : S →+* T} (hg : g.IsSubintegral) (hgf : (g.comp f).IsSubintegral) :
    f.IsSubintegral where
  isIntegral x := by
    obtain ⟨p, hp, hx⟩ := hgf.isIntegral (g x)
    have hker := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical g).mp
      hg.comap_bijective.surjective.denseRange
    have hmem : p.eval₂ f x ∈ ker g := by
      rw [mem_ker, Polynomial.hom_eval₂, hx]
    obtain ⟨n, hn⟩ := mem_nilradical.mp (hker hmem)
    exact ⟨p ^ n, hp.pow n, by rw [Polynomial.eval₂_pow, hn]⟩
  comap_bijective := by
    rw [← Function.Bijective.of_comp_iff _ hg.comap_bijective, ← PrimeSpectrum.comap_comp]
    exact hgf.comap_bijective
  residueFieldMap_bijective q := by
    obtain ⟨r, rfl⟩ := hg.comap_bijective.surjective q
    have hr := hgf.residueFieldMap_bijective r
    rw [← Ideal.ResidueField.map_comp_map _ (r.asIdeal.comap g) r.asIdeal f g
      (by rw [Ideal.comap_comap]) rfl] at hr
    exact (Function.Bijective.of_comp_iff' (hg.residueFieldMap_bijective r) _).mp hr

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

/-- Every map into a reduced semiring lifts uniquely across a surjective subintegral map. -/
theorem comp_left_bijective_of_surjective {U : Type*} [Semiring U] [IsReduced U]
    (hf : f.IsSubintegral) (hs : Function.Surjective f) :
    Function.Bijective (fun l : S →+* U ↦ l.comp f) :=
  comp_left_bijective_of_surjective_of_ker_le_nilradical hs
    ((PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).mp hf.comap_bijective.2.denseRange)

end IsSubintegral

end RingHom

namespace Ideal.Quotient

variable {R : Type*} [CommRing R]

/-- The quotient by the nilradical of a commutative ring is subintegral. -/
theorem isSubintegral_mk_nilradical : (mk (nilradical R)).IsSubintegral :=
  RingHom.IsSubintegral.of_surjective_of_ker_le_nilradical mk_surjective Ideal.mk_ker.le

end Ideal.Quotient
