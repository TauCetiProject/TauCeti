/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Irreducible

/-!
# Irreducible components: preimages, images and the component through a point

A continuous surjection whose preimages of irreducible components are irreducible induces, by
taking preimages, a bijection between the irreducible components of the target and those of the
source. Over a field, this recognises base changes along which every irreducible component stays
irreducible, that is, geometrically irreducible components.

A homeomorphism `h` induces a bijection `Homeomorph.irreducibleComponentsEquiv h` between
irreducible components that sends a component to its image under `h`.

Mathlib's `irreducibleComponent x` is a maximal irreducible set containing `x`. We bundle it as
an element `irreducibleComponentOf x` of `irreducibleComponents α`, giving a map from points to
irreducible components. When every point lies on a unique irreducible component, as in a scheme
whose stalks are integral domains, this map sends a point to the component containing it, and
`Homeomorph.irreducibleComponentsEquiv h` carries the component through `x` to the component
through `h x`.

An irreducible component has nonempty interior when there are only finitely many components, and
more generally when it meets an open subset with finitely many components. In both cases it is the
closure of its interior (`TauCeti.closure_interior_of_mem_irreducibleComponents`). The complement
of a component has the same closure as the union of the other components
(`TauCeti.closure_compl_of_mem_irreducibleComponents`), and this closure is the union itself when
there are finitely many components (`Set.Finite.closure_compl_of_mem_irreducibleComponents`).

An irreducible component which meets an open subset of `X` contained in an irreducible component is
equal to the latter (`TauCeti.eq_of_mem_irreducibleComponents_of_nonempty_inter_open`).
If all irreducible components of `X` are open, they are pairwise disjoint
(`TauCeti.pairwiseDisjoint_irreducibleComponents_of_isOpen`). If moreover `Y` has the coinduced
topology of a map `X → Y`, and every point of `Y` lies on a unique irreducible component, then all
irreducible components of `Y` are open
(`Topology.IsCoinducing.isOpen_of_mem_irreducibleComponents`).

A map sending components onto components by closure of image induces a map
`TauCeti.irreducibleComponentsMap`. The identity induces the identity on components, and
vertex maps compose when the outer map is continuous.

Under a map with discrete fibres, a preirreducible set is a single point at most exactly when its
image is (`IsPreirreducible.subsingleton_image_iff`). A space is preirreducible when it injects
into a space in which the image of every nonempty open set has dense interior
(`Function.Injective.isPreirreducible_univ_of_dense_interior_image`).
-/

public section

open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The complement of a finite union of irreducible components is open. -/
theorem Set.Finite.isOpen_compl_sUnion_of_subset_irreducibleComponents {s : Set (Set X)}
    (hs : s.Finite) (h : s ⊆ irreducibleComponents X) : IsOpen (⋃₀ s)ᶜ :=
  (hs.isClosed_sUnion fun C hC ↦ isClosed_of_mem_irreducibleComponents C (h hC)).isOpen_compl

/-- Every irreducible component has nonempty interior when there are finitely many components. -/
theorem Set.Finite.nonempty_interior_of_mem_irreducibleComponents
    (hfin : (irreducibleComponents X).Finite) {C : Set X}
    (hC : C ∈ irreducibleComponents X) : (interior C).Nonempty := by
  let U := (⋃₀ (irreducibleComponents X \ {C}))ᶜ
  have hU : closure U = C :=
    closure_sUnion_irreducibleComponents_sdiff_singleton hfin C hC
  have hU_open : IsOpen U :=
    hfin.sdiff.isOpen_compl_sUnion_of_subset_irreducibleComponents sdiff_subset
  have hU_nonempty : U.Nonempty := closure_nonempty_iff.mp (hU ▸ hC.1.nonempty)
  exact hU_nonempty.mono (interior_maximal (subset_closure.trans_eq hU) hU_open)

/-- An irreducible component meeting an open subset with finitely many irreducible components has
nonempty interior. -/
theorem IsOpen.nonempty_interior_of_mem_irreducibleComponents {U : Set X} (hU : IsOpen U)
    (hfin : (irreducibleComponents U).Finite) {C : Set X} (hC : C ∈ irreducibleComponents X)
    (hCU : (C ∩ U).Nonempty) : (interior C).Nonempty := by
  have hC' := preimage_mem_irreducibleComponents hC hU.isOpenEmbedding_subtypeVal
    (by rwa [Subtype.range_coe])
  obtain ⟨y, hy⟩ := hfin.nonempty_interior_of_mem_irreducibleComponents hC'
  exact ⟨y, interior_mono (image_preimage_subset _ C)
    (hU.isOpenMap_subtypeVal.image_interior_subset _ (mem_image_of_mem _ hy))⟩

/-- Let `Y` have the topology coinduced by a map `f : X → Y`, for instance a quotient map. If every
irreducible component of `X` is open and every point of `Y` lies on exactly one irreducible
component, then every irreducible component of `Y` is open. -/
theorem Topology.IsCoinducing.isOpen_of_mem_irreducibleComponents {f : X → Y} (hf : IsCoinducing f)
    (hX : ∀ C ∈ irreducibleComponents X, IsOpen C)
    (hY : ∀ y, ∃! D : irreducibleComponents Y, y ∈ (D : Set Y)) {D : Set Y}
    (hD : D ∈ irreducibleComponents Y) : IsOpen D := by
  refine hf.isOpen_preimage.mp (isOpen_iff_forall_mem_open.mpr fun x hx ↦
    ⟨irreducibleComponent x, image_subset_iff.mp ?_,
      hX _ (irreducibleComponent_mem_irreducibleComponents x), mem_irreducibleComponent⟩)
  -- the image of the component through `x` lies in one component, which is `D`
  obtain ⟨D', hD', h⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
    (isIrreducible_irreducibleComponent.image f hf.continuous.continuousOn)
  have hDD' : (⟨D', hD'⟩ : irreducibleComponents Y) = ⟨D, hD⟩ :=
    (hY (f x)).unique (h (mem_image_of_mem f mem_irreducibleComponent)) hx
  exact h.trans_eq (congrArg Subtype.val hDD')

/-- If `f` is a continuous surjection and the preimage of every irreducible component of `Y` is
irreducible, then `Z ↦ f ⁻¹' Z` maps the irreducible components of `Y` bijectively onto those
of `X`. -/
theorem Function.Surjective.bijOn_preimage_irreducibleComponents {f : X → Y}
    (hf : Function.Surjective f) (hc : Continuous f)
    (h : ∀ Z ∈ irreducibleComponents Y, IsIrreducible (f ⁻¹' Z)) :
    BijOn (f ⁻¹' ·) (irreducibleComponents Y) (irreducibleComponents X) := by
  have hmaps : MapsTo (f ⁻¹' ·) (irreducibleComponents Y) (irreducibleComponents X) := by
    refine fun Z hZ ↦ ⟨h Z hZ, fun T hT hZT ↦ ?_⟩
    have hle : Z ⊆ closure (f '' T) :=
      (image_preimage_eq Z hf ▸ image_mono hZT).trans subset_closure
    exact image_subset_iff.mp
      (subset_closure.trans (hZ.2 (hT.image f hc.continuousOn).closure hle))
  refine ⟨hmaps, (Set.preimage_injective.mpr hf).injOn, fun T hT ↦ ?_⟩
  obtain ⟨Z, hZ, hTZ⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    (closure (f '' T)) (hT.1.image f hc.continuousOn).closure
  have hle : T ⊆ f ⁻¹' Z := image_subset_iff.mp (subset_closure.trans hTZ)
  exact ⟨Z, hZ, subset_antisymm (hT.2 (hmaps hZ).1 hle) hle⟩

/-- A homeomorphism `h : X ≃ₜ Y` induces a bijection of irreducible components, sending a
component to its image under `h` (`Homeomorph.coe_irreducibleComponentsEquiv_apply`). It is the
inverse of Mathlib's `irreducibleComponentsEquivOfIsPreirreducibleFiber` for `h`, whose fibres are
singletons. -/
def Homeomorph.irreducibleComponentsEquiv (h : X ≃ₜ Y) :
    irreducibleComponents X ≃ irreducibleComponents Y :=
  (irreducibleComponentsEquivOfIsPreirreducibleFiber h h.continuous h.isOpenMap
    (fun _ ↦ (subsingleton_singleton.preimage h.injective).isPreirreducible)
    h.surjective).symm.toEquiv

/-- The bijection of irreducible components induced by a homeomorphism sends a component to its
image. -/
@[simp]
theorem Homeomorph.coe_irreducibleComponentsEquiv_apply (h : X ≃ₜ Y) (c : irreducibleComponents X) :
    (h.irreducibleComponentsEquiv c : Set Y) = h '' c :=
  (rfl)

/-- The inverse of the bijection of irreducible components induced by a homeomorphism sends a
component to its image under `h.symm`. -/
@[simp]
theorem Homeomorph.coe_irreducibleComponentsEquiv_symm_apply (h : X ≃ₜ Y)
    (c : irreducibleComponents Y) :
    (h.irreducibleComponentsEquiv.symm c : Set X) = h.symm '' c :=
  (congrFun h.image_symm c).symm

namespace TauCeti

variable {α : Type*} [TopologicalSpace α]

/-- An irreducible component containing the point `x`, namely Mathlib's
`irreducibleComponent x`, as an element of `irreducibleComponents α`. -/
noncomputable def irreducibleComponentOf (x : α) : irreducibleComponents α :=
  ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩

/-- The carrier of `irreducibleComponentOf x` is Mathlib's `irreducibleComponent x`. -/
@[simp]
theorem coe_irreducibleComponentOf (x : α) :
    (irreducibleComponentOf x : Set α) = irreducibleComponent x :=
  (rfl)

/-- A point lies on the irreducible component `irreducibleComponentOf x`. -/
theorem mem_irreducibleComponentOf (x : α) : x ∈ (irreducibleComponentOf x : Set α) :=
  mem_irreducibleComponent

/-- A space has an irreducible component exactly when it is nonempty. -/
theorem nonempty_irreducibleComponents_iff :
    Nonempty (irreducibleComponents α) ↔ Nonempty α :=
  ⟨fun ⟨Z⟩ ↦ Z.property.1.nonempty.to_subtype.map Subtype.val,
    fun h ↦ h.map irreducibleComponentOf⟩

/-- An irreducible component meeting an open subset supported on another component equals
that component. -/
theorem eq_of_mem_irreducibleComponents_of_nonempty_inter_open {C D U : Set X}
    (hC : C ∈ irreducibleComponents X) (hD : D ∈ irreducibleComponents X)
    (hU : IsOpen U) (hUC : U ⊆ C) (hne : (D ∩ U).Nonempty) : D = C := by
  have hDC : D ⊆ C :=
    (subset_closure_inter_of_isPreirreducible_of_isOpen hD.1.2 hU hne).trans
      (closure_minimal (inter_subset_right.trans hUC)
        (isClosed_of_mem_irreducibleComponents C hC))
  exact hDC.antisymm (hD.2 hC.1 hDC)

/-- If all irreducible components of a space are open, they are pairwise disjoint. -/
theorem pairwiseDisjoint_irreducibleComponents_of_isOpen
    (h : ∀ C ∈ irreducibleComponents α, IsOpen C) :
    (irreducibleComponents α).PairwiseDisjoint id := by
  intro C hC D hD hne
  by_contra hCD
  rw [Function.onFun_apply, id, id, not_disjoint_iff_nonempty_inter] at hCD
  exact hne (eq_of_mem_irreducibleComponents_of_nonempty_inter_open hD hC (h D hD) Subset.rfl hCD)

/-- When `x` lies on exactly one irreducible component, `irreducibleComponentOf x` is the
irreducible component containing `x`. -/
theorem irreducibleComponentOf_eq_iff_of_existsUnique {x : α}
    (h : ∃! c : irreducibleComponents α, x ∈ (c : Set α)) {c : irreducibleComponents α} :
    irreducibleComponentOf x = c ↔ x ∈ (c : Set α) :=
  ⟨fun hc ↦ hc ▸ mem_irreducibleComponentOf x, h.unique (mem_irreducibleComponentOf x)⟩

/-- A homeomorphism carries the irreducible component through `x` to the irreducible component
through `h x`, when `h x` lies on exactly one irreducible component. -/
theorem _root_.Homeomorph.irreducibleComponentsEquiv_irreducibleComponentOf (h : X ≃ₜ Y) {x : X}
    (hx : ∃! c : irreducibleComponents Y, h x ∈ (c : Set Y)) :
    h.irreducibleComponentsEquiv (irreducibleComponentOf x) = irreducibleComponentOf (h x) :=
  ((irreducibleComponentOf_eq_iff_of_existsUnique hx).2 (by
    rw [Homeomorph.coe_irreducibleComponentsEquiv_apply]
    exact Set.mem_image_of_mem h (mem_irreducibleComponentOf x))).symm

/-- The complement of an irreducible component has the same closure as the union of the other
irreducible components. -/
theorem closure_compl_of_mem_irreducibleComponents {C : Set X}
    (hC : C ∈ irreducibleComponents X) :
    closure Cᶜ = closure (⋃₀ (irreducibleComponents X \ {C})) := by
  refine Subset.antisymm (closure_mono ?_)
    (closure_minimal (sUnion_subset fun D hD ↦ ?_) isClosed_closure)
  · rw [compl_subset_iff_union, ← sUnion_insert, insert_sdiff_self_of_mem hC,
      sUnion_irreducibleComponents]
  · -- `D` is not contained in `C`, so the open set `Cᶜ` is dense in `D`.
    have h : (D ∩ Cᶜ).Nonempty := inter_compl_nonempty_iff.mpr fun h ↦
      hD.2 (Maximal.eq_of_subset hD.1 hC.1 h)
    exact (subset_closure_inter_of_isPreirreducible_of_isOpen hD.1.1.2
      (isClosed_of_mem_irreducibleComponents C hC).isOpen_compl h).trans
        (closure_mono inter_subset_right)

/-- If a space has finitely many irreducible components, the closure of the complement of one of
them is the union of the others. -/
theorem _root_.Set.Finite.closure_compl_of_mem_irreducibleComponents
    (hfin : (irreducibleComponents X).Finite) {C : Set X} (hC : C ∈ irreducibleComponents X) :
    closure Cᶜ = ⋃₀ (irreducibleComponents X \ {C}) :=
  (TauCeti.closure_compl_of_mem_irreducibleComponents hC).trans
    (isOpen_compl_iff.mp
      (hfin.sdiff.isOpen_compl_sUnion_of_subset_irreducibleComponents sdiff_subset)).closure_eq

/-- The interior of a preirreducible set, if nonempty, has the same closure as the set. -/
theorem _root_.IsPreirreducible.closure_interior_eq_closure_of_nonempty_interior {s : Set X}
    (hs : IsPreirreducible s) (h : (_root_.interior s).Nonempty) :
    closure (_root_.interior s) = closure s := by
  refine (closure_mono interior_subset).antisymm (closure_minimal ?_ isClosed_closure)
  exact (subset_closure_inter_of_isPreirreducible_of_isOpen hs isOpen_interior
    (h.mono fun _ hx ↦ ⟨interior_subset hx, hx⟩)).trans (closure_mono inter_subset_right)

/-- An irreducible component with nonempty interior is the closure of its interior. -/
theorem closure_interior_of_mem_irreducibleComponents {C : Set X}
    (hC : C ∈ irreducibleComponents X) (h : (interior C).Nonempty) : closure (interior C) = C :=
  (hC.1.2.closure_interior_eq_closure_of_nonempty_interior h).trans
    (isClosed_of_mem_irreducibleComponents C hC).closure_eq

section Maps

variable {Z : Type*} [TopologicalSpace Z]

/-- The map on irreducible components induced by a map `f` for which the closure of the image of
every irreducible component is an irreducible component: it sends a component `C` to
`closure (f '' C)`. -/
def irreducibleComponentsMap (f : X → Y)
    (hf : MapsTo (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y)) :
    irreducibleComponents X → irreducibleComponents Y :=
  hf.restrict _ _ _

/-- The carrier of the image component is the closure of the image of its carrier. -/
@[simp]
theorem coe_irreducibleComponentsMap (f : X → Y)
    (hf : MapsTo (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y))
    (C : irreducibleComponents X) :
    (irreducibleComponentsMap f hf C : Set Y) = closure (f '' C) :=
  (rfl)

/-- The induced map is injective exactly when closure of image is injective on components. -/
@[simp]
theorem _root_.Set.MapsTo.injective_irreducibleComponentsMap_iff {f : X → Y}
    (hf : MapsTo (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y)) :
    Function.Injective (irreducibleComponentsMap f hf) ↔
      InjOn (fun C ↦ closure (f '' C)) (irreducibleComponents X) := by
  simpa only [irreducibleComponentsMap] using hf.restrict_inj

/-- The induced map is surjective exactly when every target component is the closure of the
image of a source component. -/
@[simp]
theorem _root_.Set.MapsTo.surjective_irreducibleComponentsMap_iff {f : X → Y}
    (hf : MapsTo (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y)) :
    Function.Surjective (irreducibleComponentsMap f hf) ↔
      SurjOn (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y) := by
  simpa only [irreducibleComponentsMap] using hf.restrict_surjective_iff

/-- A bijection on irreducible components by closure of image induces a bijective component
map. -/
theorem _root_.Set.BijOn.bijective_irreducibleComponentsMap {f : X → Y}
    (h : BijOn (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y)) :
    Function.Bijective (irreducibleComponentsMap f h.mapsTo) := by
  simpa only [irreducibleComponentsMap] using h.bijective

/-- Taking the closure of the image under the identity preserves irreducible components. -/
theorem mapsTo_closure_image_id_irreducibleComponents :
    MapsTo (fun C ↦ closure (id '' C)) (irreducibleComponents X) (irreducibleComponents X) :=
  fun C hC ↦ by simpa only [image_id, (isClosed_of_mem_irreducibleComponents C hC).closure_eq]

/-- The identity induces the identity on irreducible components. -/
@[simp]
theorem irreducibleComponentsMap_id :
    irreducibleComponentsMap id (mapsTo_closure_image_id_irreducibleComponents (X := X)) = id :=
  funext fun C ↦ Subtype.ext <| by
    simp [(isClosed_of_mem_irreducibleComponents _ C.property).closure_eq]

/-- If `f` and a continuous `g` send components onto components by closure of image, then so
does `g ∘ f`. -/
theorem _root_.Continuous.mapsTo_closure_image_irreducibleComponents_comp {f : X → Y} {g : Y → Z}
    (hg : Continuous g)
    (hgc : MapsTo (fun C ↦ closure (g '' C)) (irreducibleComponents Y) (irreducibleComponents Z))
    (hfc : MapsTo (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y)) :
    MapsTo (fun C ↦ closure ((g ∘ f) '' C)) (irreducibleComponents X)
      (irreducibleComponents Z) := fun C hC ↦ by
  dsimp only
  rw [image_comp, ← closure_image_closure hg]
  exact hgc (hfc hC)

/-- The vertex maps of a composite of a map and a continuous map compose. -/
theorem _root_.Continuous.irreducibleComponentsMap_comp {f : X → Y} {g : Y → Z} (hg : Continuous g)
    (hgc : MapsTo (fun C ↦ closure (g '' C)) (irreducibleComponents Y) (irreducibleComponents Z))
    (hfc : MapsTo (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y)) :
    irreducibleComponentsMap (g ∘ f) (hg.mapsTo_closure_image_irreducibleComponents_comp hgc hfc) =
      irreducibleComponentsMap g hgc ∘ irreducibleComponentsMap f hfc :=
  funext fun C ↦ Subtype.ext <| by
    simp [closure_image_closure hg, ← image_comp]

end Maps

end TauCeti

omit [TopologicalSpace Y] in
/-- A preirreducible set is a single point at most exactly when its image is, under a map whose
fibres are discrete: the set lies in one fibre once its image is a point, and a preirreducible
subset of a discrete set has at most one point. No topology on the target is needed. -/
theorem IsPreirreducible.subsingleton_image_iff {f : X → Y} {s : Set X} (hs : IsPreirreducible s)
    (hf : ∀ y, IsDiscrete (f ⁻¹' {y})) : (f '' s).Subsingleton ↔ s.Subsingleton := by
  refine ⟨fun h ↦ ?_, (·.image f)⟩
  obtain rfl | ⟨a, ha⟩ := s.eq_empty_or_nonempty
  · exact subsingleton_empty
  exact ((hf (f a)).mono fun b hb ↦
    h (mem_image_of_mem f hb) (mem_image_of_mem f ha)).subsingleton_of_isPreirreducible hs

/-- A space is preirreducible when it injects into a space in which the image of every nonempty
open set has dense interior: the images of two nonempty open sets then meet. -/
theorem Function.Injective.isPreirreducible_univ_of_dense_interior_image {f : X → Y}
    (hf : Function.Injective f)
    (h : ∀ V : Set X, IsOpen V → V.Nonempty → Dense (interior (f '' V))) :
    IsPreirreducible (univ : Set X) := by
  intro V W hV hW hVne hWne
  simp only [univ_inter] at hVne hWne ⊢
  obtain ⟨y, hyV, hyW⟩ := (h W hW hWne).inter_open_nonempty _ isOpen_interior
    ((h V hV hVne).nonempty_iff.mpr ⟨f hVne.some⟩)
  obtain ⟨x, hx, rfl⟩ := interior_subset hyV
  obtain ⟨x', hx', hxx'⟩ := interior_subset hyW
  exact ⟨x, hx, hf hxx' ▸ hx'⟩
