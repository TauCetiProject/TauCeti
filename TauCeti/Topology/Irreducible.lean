/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.LocallyFinite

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

A preirreducible space has at most one irreducible component, hence finitely many
(`PreirreducibleSpace.finite_irreducibleComponents`).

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

An irreducible subset of a locally finite union of closed sets lies in one of them
(`IsIrreducible.exists_subset_of_subset_iUnion`,
`IsIrreducible.exists_mem_subset_of_subset_sUnion`). Consequently, for a set that is the
union of a locally finite family of irreducible closed sets (possibly with repetitions or nested
members), the maximal irreducible subsets—equivalently, the maximal irreducible closed subsets
(`IsClosed.maximal_isClosed_and_isIrreducible_subset_iff`)—are exactly the inclusion-maximal
members (`LocallyFinite.maximal_isIrreducible_subset_sUnion_iff`,
`LocallyFinite.maximal_isIrreducible_subset_iUnion_iff`,
`LocallyFinite.maximal_isClosed_and_isIrreducible_subset_iUnion_iff`). In particular, two locally
finite families of irreducible closed sets with the same union have the same maximal members
(`LocallyFinite.setOf_maximal_mem_eq_of_sUnion_eq`), a locally finite cover of the whole space
computes `irreducibleComponents X` (`LocallyFinite.irreducibleComponents_eq_setOf_maximal_mem`),
and an irredundant locally finite decomposition into irreducible closed sets is unique, both as a
set of subsets (`LocallyFinite.eq_setOf_maximal_isIrreducible_of_isAntichain`) and as an indexed
family up to a unique bijection of indices (`LocallyFinite.existsUnique_equiv_eq_of_iUnion_eq`).
Every closed set with finitely many irreducible components has a unique irredundant finite
decomposition into irreducible closed sets
(`IsClosed.existsUnique_finite_isAntichain_isIrreducible`).

## References

* The Stacks Project, Tag 0052, *Noetherian topological spaces*.
* G. Baumslag, A. Myasnikov, V. Remeslennikov, *Algebraic geometry over groups I. Algebraic sets
  and ideal theory*, J. Algebra 219 (1999), §3.6, Proposition 11.
-/

public section

open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A preirreducible space has finitely many irreducible components, at most one. -/
instance PreirreducibleSpace.finite_irreducibleComponents [PreirreducibleSpace X] :
    Finite (irreducibleComponents X) :=
  Set.Finite.to_subtype <| (finite_singleton univ).subset fun _ hC ↦
    (subset_univ _).antisymm <|
      hC.2 ⟨hC.1.nonempty.mono (subset_univ _), PreirreducibleSpace.isPreirreducible_univ⟩
        (subset_univ _)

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

/-! ### Locally finite unions of irreducible closed sets -/

/-- An irreducible subset of a locally finite union of closed sets is contained in one of them. -/
theorem IsIrreducible.exists_subset_of_subset_iUnion {Z : Set X} (hZ : IsIrreducible Z)
    {ι : Type*} {C : ι → Set X} (hC : LocallyFinite C) (hc : ∀ i, IsClosed (C i))
    (hZC : Z ⊆ ⋃ i, C i) : ∃ i, Z ⊆ C i := by
  obtain ⟨z, hz⟩ := hZ.nonempty
  have hF := hC.point_finite z
  have hKc : IsClosed (⋃ i : {i // z ∉ C i}, C i) :=
    (hC.comp_injective Subtype.val_injective).isClosed_iUnion fun i ↦ hc i
  have hsub : Z ⊆ ⋃ i ∈ {i | z ∈ C i}, C i := by
    refine (isPreirreducible_iff_isClosed_union_isClosed.1 hZ.2 _ _ hKc
      (hF.isClosed_biUnion fun i _ ↦ hc i) fun x hx ↦ ?_).resolve_left fun hZK ↦ ?_
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hZC hx)
      by_cases hzi : z ∈ C i
      · exact Or.inr (mem_biUnion hzi hi)
      · exact Or.inl (mem_iUnion.2 ⟨⟨i, hzi⟩, hi⟩)
    · obtain ⟨⟨i, hzi⟩, hi⟩ := mem_iUnion.1 (hZK hz)
      exact hzi hi
  have hF' : (C '' {i | z ∈ C i}).Finite := hF.image C
  obtain ⟨t, ht, hZt⟩ := isIrreducible_iff_sUnion_isClosed.1 hZ hF'.toFinset
    (by simpa [hF'.mem_toFinset] using fun i _ ↦ hc i)
    (by simpa [sUnion_image] using hsub)
  obtain ⟨i, -, rfl⟩ := hF'.mem_toFinset.1 ht
  exact ⟨i, hZt⟩

/-- An irreducible subset of a locally finite union of closed sets is contained in one of them. -/
theorem IsIrreducible.exists_mem_subset_of_subset_sUnion {Z : Set X} (hZ : IsIrreducible Z)
    {S : Set (Set X)} (hS : LocallyFinite ((↑) : S → Set X)) (hSc : ∀ t ∈ S, IsClosed t)
    (hZS : Z ⊆ ⋃₀ S) : ∃ t ∈ S, Z ⊆ t := by
  simpa using hZ.exists_subset_of_subset_iUnion hS (fun t ↦ hSc t t.property)
    (sUnion_eq_iUnion ▸ hZS)

/-- The maximal irreducible subsets of a locally finite union of irreducible closed sets are
exactly the inclusion-maximal members of the union. The members need not be pairwise
incomparable. -/
theorem LocallyFinite.maximal_isIrreducible_subset_sUnion_iff {S : Set (Set X)}
    (hS : LocallyFinite ((↑) : S → Set X)) (hSc : ∀ t ∈ S, IsClosed t)
    (hSi : ∀ t ∈ S, IsIrreducible t) {Z : Set X} :
    Maximal (fun Z ↦ IsIrreducible Z ∧ Z ⊆ ⋃₀ S) Z ↔ Maximal (· ∈ S) Z :=
  maximal_iff_maximal_of_imp_of_forall
    (fun _ ht ↦ ⟨hSi _ ht, subset_sUnion_of_mem ht⟩)
    (fun _ hW ↦ by
      obtain ⟨t, ht, hWt⟩ := hW.1.exists_mem_subset_of_subset_sUnion hS hSc hW.2
      exact ⟨t, hWt, ht⟩)

/-- The maximal irreducible closed subsets of a closed set are its maximal irreducible subsets. -/
theorem IsClosed.maximal_isClosed_and_isIrreducible_subset_iff {Y : Set X} (hY : IsClosed Y)
    {Z : Set X} :
    Maximal (fun Z ↦ IsClosed Z ∧ IsIrreducible Z ∧ Z ⊆ Y) Z ↔
      Maximal (fun Z ↦ IsIrreducible Z ∧ Z ⊆ Y) Z :=
  (maximal_iff_maximal_of_imp_of_forall
    (fun _ hW ↦ hW.2)
    (fun _ hW ↦ ⟨closure _, subset_closure, isClosed_closure, hW.1.closure,
      closure_minimal hW.2 hY⟩)).symm

/-- The maximal irreducible subsets of the union of a locally finite family of irreducible closed
sets `C i` are exactly the inclusion-maximal `C i`. The family may contain repeated members and
members contained in other members. -/
theorem LocallyFinite.maximal_isIrreducible_subset_iUnion_iff {ι : Type*} {C : ι → Set X}
    (hC : LocallyFinite C) (hc : ∀ i, IsClosed (C i)) (hi : ∀ i, IsIrreducible (C i))
    {Z : Set X} :
    Maximal (fun Z ↦ IsIrreducible Z ∧ Z ⊆ ⋃ i, C i) Z ↔
      ∃ i, Z = C i ∧ ∀ j, C i ⊆ C j → C j ⊆ C i := by
  rw [← sUnion_range, hC.on_range.maximal_isIrreducible_subset_sUnion_iff
    (forall_mem_range.2 hc) (forall_mem_range.2 hi)]
  constructor
  · rintro ⟨⟨i, rfl⟩, h⟩
    exact ⟨i, rfl, fun j hj ↦ h ⟨j, rfl⟩ hj⟩
  · rintro ⟨i, rfl, h⟩
    exact ⟨⟨i, rfl⟩, by rintro _ ⟨j, rfl⟩ hj; exact h j hj⟩

/-- The maximal irreducible closed subsets of the union of a locally finite family of irreducible
closed sets `C i` are exactly the inclusion-maximal `C i`. The family may contain repeated members
and members contained in other members. -/
theorem LocallyFinite.maximal_isClosed_and_isIrreducible_subset_iUnion_iff {ι : Type*}
    {C : ι → Set X} (hC : LocallyFinite C) (hc : ∀ i, IsClosed (C i))
    (hi : ∀ i, IsIrreducible (C i)) {Z : Set X} :
    Maximal (fun Z ↦ IsClosed Z ∧ IsIrreducible Z ∧ Z ⊆ ⋃ i, C i) Z ↔
      ∃ i, Z = C i ∧ ∀ j, C i ⊆ C j → C j ⊆ C i := by
  rw [(hC.isClosed_iUnion hc).maximal_isClosed_and_isIrreducible_subset_iff,
    hC.maximal_isIrreducible_subset_iUnion_iff hc hi]

/-- Two locally finite families of irreducible closed sets with the same union have the same
inclusion-maximal members: adding or removing members contained in other members changes
neither. -/
theorem LocallyFinite.setOf_maximal_mem_eq_of_sUnion_eq {S T : Set (Set X)}
    (hS : LocallyFinite ((↑) : S → Set X)) (hSc : ∀ t ∈ S, IsClosed t)
    (hSi : ∀ t ∈ S, IsIrreducible t) (hT : LocallyFinite ((↑) : T → Set X))
    (hTc : ∀ t ∈ T, IsClosed t) (hTi : ∀ t ∈ T, IsIrreducible t) (h : ⋃₀ S = ⋃₀ T) :
    {Z | Maximal (· ∈ S) Z} = {Z | Maximal (· ∈ T) Z} := by
  refine Set.ext fun Z ↦ (hS.maximal_isIrreducible_subset_sUnion_iff hSc hSi).symm.trans ?_
  rw [h]
  exact hT.maximal_isIrreducible_subset_sUnion_iff hTc hTi

/-- If a locally finite family of irreducible closed sets covers the whole space, then the
irreducible components of the space are the inclusion-maximal members of the cover. -/
theorem LocallyFinite.irreducibleComponents_eq_setOf_maximal_mem {S : Set (Set X)}
    (hS : LocallyFinite ((↑) : S → Set X)) (hSc : ∀ t ∈ S, IsClosed t)
    (hSi : ∀ t ∈ S, IsIrreducible t) (hSU : ⋃₀ S = univ) :
    irreducibleComponents X = {Z | Maximal (· ∈ S) Z} := by
  refine Set.ext fun Z ↦ Iff.trans ?_ (hS.maximal_isIrreducible_subset_sUnion_iff hSc hSi)
  simp [irreducibleComponents, hSU]

/-- If `C i` is an irreducible, inclusion-maximal member of a locally finite family of closed sets
`C` and `D` is a locally finite family of irreducible closed sets with
`C i ⊆ ⋃ k, D k ⊆ ⋃ j, C j`, then `C i` equals an inclusion-maximal `D k`. The other `C j` need
not be irreducible, and members of either family may be repeated or contained in one another. -/
theorem LocallyFinite.exists_eq_of_subset_iUnion_of_iUnion_subset {ι κ : Type*} {C : ι → Set X}
    {D : κ → Set X} (hClf : LocallyFinite C) (hCc : ∀ j, IsClosed (C j))
    (hDlf : LocallyFinite D) (hDc : ∀ k, IsClosed (D k)) (hDi : ∀ k, IsIrreducible (D k))
    {i : ι} (hCD : C i ⊆ ⋃ k, D k) (hDC : ⋃ k, D k ⊆ ⋃ j, C j) (hCi : IsIrreducible (C i))
    (hC : ∀ j, C i ⊆ C j → C j ⊆ C i) :
    ∃ k, C i = D k ∧ ∀ l, D k ⊆ D l → D l ⊆ D k := by
  refine (hDlf.maximal_isIrreducible_subset_iUnion_iff hDc hDi).1
    ⟨⟨hCi, hCD⟩, fun W hW hCW ↦ ?_⟩
  obtain ⟨j, hj⟩ := hW.1.exists_subset_of_subset_iUnion hClf hCc (hW.2.trans hDC)
  exact hj.trans (hC j (hCW.trans hj))

/-! ### Irredundant decompositions -/

/-- The members of an irredundant locally finite decomposition into irreducible closed sets are
exactly the maximal irreducible subsets of their union. In particular such a decomposition is
unique. -/
theorem LocallyFinite.eq_setOf_maximal_isIrreducible_of_isAntichain {S : Set (Set X)}
    (hS : LocallyFinite ((↑) : S → Set X)) (hSc : ∀ t ∈ S, IsClosed t)
    (hSi : ∀ t ∈ S, IsIrreducible t) (hSa : IsAntichain (· ⊆ ·) S) :
    S = {Z | Maximal (fun Z ↦ IsIrreducible Z ∧ Z ⊆ ⋃₀ S) Z} :=
  Set.ext fun _ ↦ hSa.maximal_mem_iff.symm.trans
    (hS.maximal_isIrreducible_subset_sUnion_iff hSc hSi).symm

/-- Two irredundant locally finite decompositions of the same set into irreducible closed sets
agree up to a unique bijection of their indices. -/
theorem LocallyFinite.existsUnique_equiv_eq_of_iUnion_eq {ι κ : Type*} {C : ι → Set X}
    {D : κ → Set X} (hClf : LocallyFinite C) (hCc : ∀ i, IsClosed (C i))
    (hCi : ∀ i, IsIrreducible (C i)) (hC : ∀ i j, C i ⊆ C j → i = j)
    (hDlf : LocallyFinite D) (hDc : ∀ k, IsClosed (D k)) (hDi : ∀ k, IsIrreducible (D k))
    (hD : ∀ k l, D k ⊆ D l → k = l) (h : ⋃ i, C i = ⋃ k, D k) :
    ∃! e : ι ≃ κ, ∀ i, C i = D (e i) := by
  have hCinj : Function.Injective C := fun i j hij ↦ hC i j hij.le
  have hDinj : Function.Injective D := fun k l hkl ↦ hD k l hkl.le
  have hCa : IsAntichain (· ⊆ ·) (range C) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hij
    exact hne (congrArg C (hC i j hij))
  have hDa : IsAntichain (· ⊆ ·) (range D) := by
    rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ hne hkl
    exact hne (congrArg D (hD k l hkl))
  have hr : range C = range D := by
    rw [hClf.on_range.eq_setOf_maximal_isIrreducible_of_isAntichain (forall_mem_range.2 hCc)
        (forall_mem_range.2 hCi) hCa,
      hDlf.on_range.eq_setOf_maximal_isIrreducible_of_isAntichain (forall_mem_range.2 hDc)
        (forall_mem_range.2 hDi) hDa, sUnion_range, sUnion_range, h]
  have he := Equiv.map_ofInjectiveRange_apply hCinj hDinj hr
  exact ⟨.ofInjectiveRange C D hCinj hDinj hr, fun i ↦ (he i).symm,
    fun e he' ↦ Equiv.ext fun i ↦ hDinj ((he' i).symm.trans (he i).symm)⟩

/-- Every closed set with finitely many irreducible components has a unique irredundant finite
decomposition into irreducible closed sets. -/
theorem IsClosed.existsUnique_finite_isAntichain_isIrreducible {s : Set X} (hs : IsClosed s)
    [Finite (irreducibleComponents s)] :
    ∃! S : Set (Set X), S.Finite ∧ (∀ t ∈ S, IsClosed t) ∧ (∀ t ∈ S, IsIrreducible t) ∧
      IsAntichain (· ⊆ ·) S ∧ s = ⋃₀ S := by
  let S : Set (Set X) := ((↑) '' ·) '' irreducibleComponents s
  have hSf : S.Finite := (toFinite (irreducibleComponents s)).image _
  have hSc : ∀ t ∈ S, IsClosed t := by
    rintro _ ⟨C, hC, rfl⟩
    exact hs.isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_of_mem_irreducibleComponents C hC)
  have hSi : ∀ t ∈ S, IsIrreducible t := by
    rintro _ ⟨C, hC, rfl⟩
    exact hC.1.image _ continuous_subtypeVal.continuousOn
  have hSanti : IsAntichain (· ⊆ ·) S :=
    (setOfPred_maximal_antichain IsIrreducible).image (Subtype.val '' ·)
      fun _ _ h ↦ (image_subset_image_iff Subtype.val_injective).1 h
  have hsU : s = ⋃₀ S := by
    simp [S, ← image_iUnion₂, ← sUnion_eq_biUnion, sUnion_irreducibleComponents]
  refine ⟨S, ⟨hSf, hSc, hSi, hSanti, hsU⟩, ?_⟩
  rintro T ⟨hTf, hTc, hTi, hTanti, hTs⟩
  have := hSf.to_subtype
  have := hTf.to_subtype
  rw [(locallyFinite_of_finite _).eq_setOf_maximal_isIrreducible_of_isAntichain hTc hTi hTanti,
    (locallyFinite_of_finite _).eq_setOf_maximal_isIrreducible_of_isAntichain hSc hSi hSanti,
    ← hTs, ← hsU]
