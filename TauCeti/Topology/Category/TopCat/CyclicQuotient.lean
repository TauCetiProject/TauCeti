/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.Homeomorph.Defs

import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Homeomorph.Semiconj

/-!
# Quotients of topological spaces by a homeomorphism

Let `φ` be a homeomorphism of a topological space `X` and let `q : X ⟶ Z` be a coequalizer of `𝟙 X`
and `φ` in `TopCat`. This file describes `Z` by the orbits of the integer powers of `φ`, taking the
colimit property of `q` as a hypothesis, so that the results apply to every construction of the
quotient. Conversely, it recognizes `q` as such a coequalizer from its topology and its fibres.

The homeomorphism is an argument `e : X ≃ₜ X` with `⇑φ = e`, so that the integer powers can be taken
in the form in which they are known in an application.

## Main results

* `TopCat.apply_eq_apply_iff_of_isColimit_cyclicQuotient`: the fibres of `q` are the orbits of `φ`.
* `TopCat.isOpenQuotientMap_of_isColimit_cyclicQuotient`: `q` is an open quotient map.
* `TopCat.injOn_of_disjoint_preimage_zpow`: `q` is injective on a set disjoint from its translates
  by the nonzero powers of `φ`, for instance a wandering open.
* `TopCat.preimage_eq_iUnion_preimage_zpow`: the preimage of the image of a set is the union of the
  translates of the set.
* `TopCat.isColimitCyclicQuotientCoforkOfIsQuotientMap`: conversely, a quotient map
  whose fibres are the orbits of `φ` is a coequalizer of `𝟙 X` and `φ`.
-/

public section

open CategoryTheory CategoryTheory.Limits Topology

namespace TopCat

universe u

variable {X Z : TopCat.{u}} {φ : X ⟶ X} {q : X ⟶ Z} {w : 𝟙 X ≫ q = φ ≫ q}
  {e : X ≃ₜ X}

section OfIsColimit

variable (hq : IsColimit (Cofork.ofπ q w)) (he : ⇑φ = e)
include hq he

/-- **The points of the quotient are the orbits**: two points of `X` have the same image in the
quotient by `φ` exactly when an integer power of `φ` carries one to the other. -/
theorem apply_eq_apply_iff_of_isColimit_cyclicQuotient {x y : X} :
    q x = q y ↔ ∃ n : ℤ, (e ^ n) y = x := by
  have hw : Function.Semiconj q e (1 : Z ≃ₜ Z) := fun x ↦ he ▸ (congr($w x)).symm
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ hn ▸ by simpa using hw.homeomorph_zpow_right n y⟩
  -- the projection onto the set of orbits factors through `q`
  let p : X ⟶ TopCat.of (MulAction.orbitRel.Quotient (Subgroup.zpowers e) X) :=
    TopCat.ofHom ⟨Quotient.mk _, continuous_quot_mk⟩
  have hp : 𝟙 _ ≫ p = φ ≫ p := by
    ext x
    refine Quotient.sound (MulAction.mem_orbit_zpowers_iff.mpr ⟨-1, ?_⟩)
    rw [zpow_neg_one, inv_smul_eq_iff]
    exact congrFun he x
  have hd := Cofork.IsColimit.π_desc' hq p hp
  exact MulAction.mem_orbit_zpowers_iff.mp
    (Quotient.exact (congr($hd x).symm.trans ((congrArg _ h).trans congr($hd y))))

/-- The projection onto the quotient by a homeomorphism is an open quotient map. -/
theorem isOpenQuotientMap_of_isColimit_cyclicQuotient : IsOpenQuotientMap q := by
  have hquot : IsQuotientMap q := isQuotientMap_of_isColimit_cofork _ hq
  refine hquot.isOpenQuotientMap_of_fibers_eq_orbits (G := Subgroup.zpowers e) fun x y ↦ ?_
  simp only [apply_eq_apply_iff_of_isColimit_cyclicQuotient hq he, MulAction.mem_orbit_zpowers_iff,
    Homeomorph.smul_def]

/-- The projection to the quotient is injective on a set, open or not, that is disjoint from its
translates by the nonzero powers of `φ`. -/
theorem injOn_of_disjoint_preimage_zpow {V : Set X}
    (hV : ∀ k : ℤ, k ≠ 0 → Disjoint (⇑(e ^ k) ⁻¹' V) V) : Set.InjOn q V := by
  intro x hx y hy hxy
  obtain ⟨n, rfl⟩ := (apply_eq_apply_iff_of_isColimit_cyclicQuotient hq he).mp hxy
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (Set.disjoint_left.mp (hV n hn) hx hy).elim

/-- If `U` is the image of `V` in the quotient, the preimage of `U` is the union of the translates
of `V` by the integer powers of `φ`. -/
theorem preimage_eq_iUnion_preimage_zpow {V : Set X} {U : Set Z} (hVU : V ⊆ q ⁻¹' U)
    (hU : U ⊆ q '' V) : q ⁻¹' U = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_preimage]
  refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · obtain ⟨y, hy, hxy⟩ := hU hx
    obtain ⟨k, hk⟩ := (apply_eq_apply_iff_of_isColimit_cyclicQuotient hq he).mp hxy
    exact ⟨k, hk ▸ hy⟩
  · exact (apply_eq_apply_iff_of_isColimit_cyclicQuotient hq he).mpr ⟨k, rfl⟩ ▸ hVU hk

end OfIsColimit

/-- **Recognizing the quotient by a homeomorphism**: a quotient map `q` with `q ∘ φ = q` is a
coequalizer of the identity and `φ` when any two points with the same image are related by an
integer power of `φ`. -/
noncomputable def isColimitCyclicQuotientCoforkOfIsQuotientMap (he : ⇑φ = e) (hq : IsQuotientMap q)
    (h : ∀ x y, q x = q y → ∃ n : ℤ, (e ^ n) y = x) : IsColimit (Cofork.ofπ q w) :=
  Cofork.IsColimit.mk' _ fun s ↦
    have hs : Function.Semiconj s.π e (1 : s.pt ≃ₜ s.pt) := fun x ↦ he ▸ congr($s.condition x).symm
    have hfac : Function.FactorsThrough s.π q := fun x y hxy ↦ by
      obtain ⟨n, rfl⟩ := h x y hxy
      simpa using hs.homeomorph_zpow_right n y
    have hlift : q ≫ TopCat.ofHom (hq.lift s.π.hom hfac) = s.π :=
      TopCat.hom_ext (hq.lift_comp s.π.hom hfac)
    have : Epi q := (TopCat.epi_iff_surjective q).mpr hq.surjective
    ⟨TopCat.ofHom (hq.lift s.π.hom hfac), hlift, fun hm ↦ (cancel_epi q).mp (hm.trans hlift.symm)⟩

end TopCat
