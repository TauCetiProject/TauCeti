/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.Category.TopCat.Opens
public import TauCeti.Dynamics.WanderingSet
public import TauCeti.Topology.Sets.Opens.Translate

import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Quotients of topological spaces by a homeomorphism

Let `φ` be a homeomorphism of a topological space `X` and let `q : X ⟶ Z` be a coequalizer of `𝟙 X`
and `φ` in `TopCat`. This file describes `Z` by the orbits of the integer powers of `φ`, taking the
colimit property of `q` as a hypothesis, so that the results apply to every construction of the
quotient. Conversely, it recognizes `q` as such a coequalizer from its topology and its fibres. For
both statements on the fibres, `φ` need only be a continuous bijection; that `q` is open uses that
`φ` is a homeomorphism.

The bijection is an argument `e : Equiv.Perm X` with `⇑φ = e`, and the homeomorphism an argument
`e : X ≃ₜ X`, so that the integer powers can be taken in the form in which they are known in an
application.

The description of the fibres is what `Equiv.Perm.injOn_of_disjoint_preimage_zpow`,
`Equiv.Perm.preimage_eq_iUnion_preimage_zpow` and their versions for homeomorphisms ask for: `q` is
injective on wandering opens, and the preimage of the image of a set is the union of its translates.

## Main results

* `TopCat.opensMap_obj_opensTranslate`: the preimage of a translate `φ⁻ᵏ V` under `φ` is the next
  one, and `TopCat.opensMap_obj_eq_of_eq_iUnion`: the union of the translates is stable under `φ`.
* `TopCat.apply_eq_apply_iff_of_isColimit_cyclicQuotient`: the fibres of `q` are the orbits of `φ`.
  `TopCat.apply_eq_apply_iff_perm_zpow_of_isColimit_cyclicQuotient` is the version for a continuous
  bijection `φ`.
* `TopCat.isOpenQuotientMap_of_isColimit_cyclicQuotient`: `q` is an open quotient map.
* `TopCat.preimage_eq_iUnion_preimage_zpow_of_isColimit_cyclicQuotient`: the preimage of the image
  of a set is the union of its translates.
* `TopCat.exists_isWanderingOpen_of_isColimit_cyclicQuotient`: if there are no non-wandering points,
  the images of the wandering opens are a basis of the topology of the quotient.
* `TopCat.isColimitCyclicQuotientCoforkOfIsQuotientMap`: conversely, a quotient map
  whose fibres are the orbits of `φ` is a coequalizer of `𝟙 X` and `φ`.
-/

public section

open CategoryTheory CategoryTheory.Limits Topology TauCeti

namespace TopCat

universe u

variable {X Z : TopCat.{u}} {φ : X ⟶ X} {q : X ⟶ Z} {w : 𝟙 X ≫ q = φ ≫ q}

/-- The preimage of `e⁻ᵏ V` under `e` is `e⁻⁽ᵏ⁺¹⁾ V`. -/
theorem opensMap_obj_opensTranslate {e : X ≃ₜ X} {V : TopologicalSpace.Opens X} (he : ⇑φ = e)
    (k : ℤ) : (TopologicalSpace.Opens.map φ).obj (e.opensTranslate V k) =
      e.opensTranslate V (k + 1) := by
  ext x
  simp [he, zpow_add_one]

/-- The union `W` of the translates of an open by the powers of `φ` is stable under `φ`: its
preimage is `W`. -/
theorem opensMap_obj_eq_of_eq_iUnion {e : X ≃ₜ X} {V W : TopologicalSpace.Opens X}
    (he : ⇑φ = e) (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) :
    (TopologicalSpace.Opens.map φ).obj W = W := by
  obtain rfl := Homeomorph.iSup_opensTranslate_eq hW
  rw [TopologicalSpace.Opens.map_iSup]
  simp only [Function.comp_def, opensMap_obj_opensTranslate he]
  exact (Equiv.addRight (1 : ℤ)).iSup_comp (g := e.opensTranslate V)

section OfIsColimit

variable (hq : IsColimit (Cofork.ofπ q w))
include hq

/-- **The points of the quotient are the orbits**: two points of `X` have the same image in the
quotient by a continuous bijection `φ` exactly when an integer power of `φ` carries one to the
other. -/
theorem apply_eq_apply_iff_perm_zpow_of_isColimit_cyclicQuotient {e : Equiv.Perm X} (he : ⇑φ = e)
    {x y : X} : q x = q y ↔ ∃ n : ℤ, (e ^ n) y = x := by
  -- here and below, a composite in `TopCat` is evaluated at a point by definition
  have hw : Function.Semiconj q e (1 : Equiv.Perm Z) := fun x ↦ he ▸ (congr($w x)).symm
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ hn ▸ by simpa using hw.perm_zpow_right n y⟩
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

/-- **The points of the quotient are the orbits**: two points of `X` have the same image in the
quotient by a homeomorphism `φ` exactly when an integer power of `φ` carries one to the other. -/
theorem apply_eq_apply_iff_of_isColimit_cyclicQuotient {e : X ≃ₜ X} (he : ⇑φ = e) {x y : X} :
    q x = q y ↔ ∃ n : ℤ, (e ^ n) y = x := by
  simp only [Homeomorph.coe_zpow]
  exact apply_eq_apply_iff_perm_zpow_of_isColimit_cyclicQuotient hq he

/-- The projection onto the quotient by a homeomorphism is an open quotient map. -/
theorem isOpenQuotientMap_of_isColimit_cyclicQuotient {e : X ≃ₜ X} (he : ⇑φ = e) :
    IsOpenQuotientMap q := by
  have hquot : IsQuotientMap q := isQuotientMap_of_isColimit_cofork _ hq
  refine hquot.isOpenQuotientMap_of_fibers_eq_orbits (G := Subgroup.zpowers e) fun x y ↦ ?_
  simp only [apply_eq_apply_iff_of_isColimit_cyclicQuotient hq he, MulAction.mem_orbit_zpowers_iff,
    Homeomorph.smul_def]

/-- The preimage of the image `U` of a set `V` in the quotient by a homeomorphism is the union of
the translates of `V` by the integer powers of the homeomorphism. -/
theorem preimage_eq_iUnion_preimage_zpow_of_isColimit_cyclicQuotient {e : X ≃ₜ X} (he : ⇑φ = e)
    {V : Set X} {U : Set Z} (hVU : V ⊆ q ⁻¹' U) (hU : U ⊆ q '' V) :
    q ⁻¹' U = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V :=
  e.preimage_eq_iUnion_preimage_zpow
    (fun _ _ ↦ apply_eq_apply_iff_of_isColimit_cyclicQuotient hq he) hVU hU

/-- **The images of the wandering opens are a basis of the quotient** by a homeomorphism without
non-wandering points: every neighbourhood `U` of a point `z` contains the image `W ∋ z` of a
wandering open `V`. The preimage of `W` is the union of the translates of `V`. -/
theorem exists_isWanderingOpen_of_isColimit_cyclicQuotient {e : X ≃ₜ X} (he : ⇑φ = e)
    (hφ : nonwanderingSet φ = ∅) {U : TopologicalSpace.Opens Z} {z : Z} (hz : z ∈ U) :
    ∃ (V : TopologicalSpace.Opens X) (W : TopologicalSpace.Opens Z), IsWanderingOpen e V ∧
      z ∈ W ∧ W ≤ U ∧ q '' V = W ∧ q ⁻¹' W = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V := by
  have hopen := isOpenQuotientMap_of_isColimit_cyclicQuotient hq he
  obtain ⟨x, rfl⟩ := hopen.surjective z
  obtain ⟨V, hV, hx⟩ := notMem_nonwanderingSet_iff.mp (hφ ▸ Set.notMem_empty x)
  have hVU : IsOpen (V ∩ q ⁻¹' U) := hV.isOpen.inter (U.isOpen.preimage hopen.continuous)
  exact ⟨⟨_, hVU⟩, ⟨_, hopen.isOpenMap _ hVU⟩, he ▸ hV.mono hVU Set.inter_subset_left,
    ⟨x, ⟨hx, hz⟩, rfl⟩, Set.image_subset_iff.mpr Set.inter_subset_right, rfl,
    preimage_eq_iUnion_preimage_zpow_of_isColimit_cyclicQuotient hq he
      (Set.subset_preimage_image _ _) subset_rfl⟩

end OfIsColimit

/-- **Recognizing the quotient by a homeomorphism**, or by a continuous bijection `φ`: a quotient
map `q` with `q ∘ φ = q` is a coequalizer of the identity and `φ` when any two points with the same
image are related by an integer power of `φ`. -/
noncomputable def isColimitCyclicQuotientCoforkOfIsQuotientMap {e : Equiv.Perm X} (he : ⇑φ = e)
    (hq : IsQuotientMap q) (h : ∀ x y, q x = q y → ∃ n : ℤ, (e ^ n) y = x) :
    IsColimit (Cofork.ofπ q w) :=
  Cofork.IsColimit.mk' _ fun s ↦
    -- the composites in `TopCat` are evaluated at a point by definition
    have hs : Function.Semiconj s.π e (1 : Equiv.Perm s.pt) := fun x ↦
      he ▸ congr($s.condition x).symm
    have hfac : Function.FactorsThrough s.π q := fun x y hxy ↦ by
      obtain ⟨n, rfl⟩ := h x y hxy
      simpa using hs.perm_zpow_right n y
    have hlift : q ≫ TopCat.ofHom (hq.lift s.π.hom hfac) = s.π :=
      TopCat.hom_ext (hq.lift_comp s.π.hom hfac)
    have : Epi q := (TopCat.epi_iff_surjective q).mpr hq.surjective
    ⟨TopCat.ofHom (hq.lift s.π.hom hfac), hlift, fun hm ↦ (cancel_epi q).mp (hm.trans hlift.symm)⟩

end TopCat
