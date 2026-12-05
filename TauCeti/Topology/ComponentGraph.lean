/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Topology.Connected.Clopen
public import TauCeti.Topology.Irreducible
public import TauCeti.Topology.NoetherianSpace.IrreducibleComponents
public import TauCeti.Topology.Sober


/-!
# The component graph of a topological space

The *component graph* `TauCeti.componentGraph X` of a topological space `X` is the simple graph
whose vertices are the irreducible components of `X`, two distinct components being adjacent
when they meet. For a Noetherian space, for instance the underlying space of a Noetherian scheme,
it is a finite graph. It records how the components of a reducible curve, such as a fibre of a
fibred surface, are glued together, and it is connected exactly when the space is.

A map `f : X → Y` such that the closure of the image of every irreducible component of `X` is an
irreducible component of `Y` induces a map `irreducibleComponentsMap f hf` on vertices, compatible
with identities and composites. Continuous generalizing maps between quasi-sober spaces, such as
flat morphisms of schemes (`AlgebraicGeometry.Flat.generalizingMap`) and in particular base
changes along field extensions, have this property
(`GeneralizingMap.mapsTo_closure_image_irreducibleComponents`). Adjacent components are sent to
adjacent or equal components, so an injective vertex map preserves adjacency. Even a bijective
vertex map need not reflect it: the normalization `ℙ¹ ⊔ ℙ¹ → V(xy) ⊆ ℙ²` of two meeting lines is
a bijection on components, but only the target graph has an edge. For a surjective generalizing
map into a quasi-sober space, such as the base change of a scheme along a field extension, a
bijective vertex map is an isomorphism of component graphs (`componentGraphIsoOfBijOn`).

## Main declarations

* `TauCeti.componentGraph`: the component graph of a topological space; its vertex type is
  finite for a Noetherian space.
* `TauCeti.componentGraph_eq_bot_iff`: it has no edges exactly when the irreducible components
  are pairwise disjoint.
* `TauCeti.componentGraph_connected_iff`: with finitely many components, the component graph is
  connected exactly when the space is.
* `TauCeti.irreducibleComponentsMap`: the vertex map induced by a map sending components onto
  components by closure of image, with `TauCeti.irreducibleComponentsMap_id` and
  `TauCeti.irreducibleComponentsMap_comp`.
* `TauCeti.componentGraph_adj_irreducibleComponentsMap`: adjacent components go to adjacent or
  equal components.
* `TauCeti.componentGraphIsoOfBijOn`: for a surjective generalizing map, a bijection on
  components by closure of image is an isomorphism of component graphs.

## References

* S. Schröer, *There is no Enriques surface over the integers*, Annals of Mathematics 197
  (2023), §1, for the graph of irreducible components and its behaviour under field extension.
-/

public section

open Set Topology

namespace TauCeti

variable (X : Type*) [TopologicalSpace X]

/-- The **component graph** of a topological space: the simple graph on its irreducible
components in which two distinct components are adjacent when they meet. -/
def componentGraph : SimpleGraph (irreducibleComponents X) where
  Adj Z W := Z ≠ W ∧ ((Z : Set X) ∩ W).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Set.inter_comm (α := X) _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

variable {X}

@[simp]
theorem componentGraph_adj {Z W : irreducibleComponents X} :
    (componentGraph X).Adj Z W ↔ Z ≠ W ∧ ((Z : Set X) ∩ W).Nonempty :=
  Iff.rfl

/-- The component graph has no edges exactly when the irreducible components are pairwise
disjoint, for instance when the space is irreducible. -/
theorem componentGraph_eq_bot_iff :
    componentGraph X = ⊥ ↔ (irreducibleComponents X).PairwiseDisjoint id := by
  rw [← SimpleGraph.edgeSet_eq_empty, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h Z hZ W hW hZW ↦ ?_, fun h e he ↦ ?_⟩
  · rw [Function.onFun, id, id, Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    exact fun hne ↦ h s(⟨Z, hZ⟩, ⟨W, hW⟩) ⟨fun he ↦ hZW (congrArg Subtype.val he), hne⟩
  · induction e using Sym2.ind with
    | _ Z W =>
      obtain ⟨hZW, hne⟩ := he
      exact (h Z.property W.property (fun he ↦ hZW (Subtype.ext he))).ne_of_mem hne.some_mem.1
        hne.some_mem.2 rfl

/-- If the component graph is connected, then so is the space. -/
theorem connectedSpace_of_componentGraph_connected (h : (componentGraph X).Connected) :
    ConnectedSpace X := by
  have : Nonempty X := nonempty_irreducibleComponents_iff.mp h.nonempty
  refine connectedSpace_iff_clopen.mpr ⟨inferInstance, fun s hs ↦ ?_⟩
  refine or_iff_not_imp_left.mpr fun hne ↦ ?_
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty'.mpr hne
  let Z₀ : irreducibleComponents X :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  -- Each irreducible component is connected, so it lies in `s` as soon as it meets `s`.
  have hsub (Z : irreducibleComponents X) (hZ : ((Z : Set X) ∩ s).Nonempty) : (Z : Set X) ⊆ s :=
    Z.property.1.isPreirreducible.isPreconnected.subset_isClopen hs hZ
  have hZ₀ : (Z₀ : Set X) ⊆ s := hsub Z₀ ⟨x, mem_irreducibleComponent, hx⟩
  -- Every component reachable from `Z₀` lies in `s`, since adjacent components meet.
  have hreach (W : irreducibleComponents X) (hW : (componentGraph X).Reachable Z₀ W) :
      (W : Set X) ⊆ s := by
    replace hW := (SimpleGraph.reachable_iff_reflTransGen _ _).mp hW
    induction hW with
    | refl => exact hZ₀
    | tail _ hadj ih =>
      obtain ⟨z, hzZ, hzW⟩ := hadj.2
      exact hsub _ ⟨z, hzW, ih hzZ⟩
  refine Set.eq_univ_of_forall fun y ↦ ?_
  let Z : irreducibleComponents X :=
    ⟨irreducibleComponent y, irreducibleComponent_mem_irreducibleComponents y⟩
  exact hreach Z (h.preconnected Z₀ Z) mem_irreducibleComponent

/-- With finitely many irreducible components, a connected space has a connected component
graph. -/
theorem componentGraph_connected [Finite (irreducibleComponents X)] [ConnectedSpace X] :
    (componentGraph X).Connected := by
  have : Nonempty (irreducibleComponents X) := nonempty_irreducibleComponents_iff.mpr inferInstance
  refine ⟨fun Z₀ W ↦ ?_⟩
  let R : Set (irreducibleComponents X) := {W | (componentGraph X).Reachable Z₀ W}
  let U : Set X := ⋃ Z ∈ R, (Z : Set X)
  let V : Set X := ⋃ Z ∈ Rᶜ, (Z : Set X)
  have hclosed (S : Set (irreducibleComponents X)) : IsClosed (⋃ Z ∈ S, (Z : Set X)) :=
    S.toFinite.isClosed_biUnion fun Z _ ↦ isClosed_of_mem_irreducibleComponents _ Z.property
  have hcover : U ∪ V = univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    let Z : irreducibleComponents X :=
      ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
    by_cases hZ : Z ∈ R
    · exact Or.inl (Set.mem_biUnion hZ mem_irreducibleComponent)
    · exact Or.inr (Set.mem_biUnion hZ mem_irreducibleComponent)
  -- A point on a reachable component and on another component makes the latter reachable.
  have hdisj : U ∩ V = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hU, hV⟩ ↦ ?_
    obtain ⟨Z, hZ, hxZ⟩ := Set.mem_iUnion₂.mp hU
    obtain ⟨Z', hZ', hxZ'⟩ := Set.mem_iUnion₂.mp hV
    refine hZ' (hZ.trans (SimpleGraph.Adj.reachable ⟨fun h ↦ hZ' (h ▸ hZ), x, hxZ, hxZ'⟩))
  have hUV : U = Vᶜ := by
    ext x
    refine ⟨fun hxU hxV ↦ (Set.eq_empty_iff_forall_notMem.mp hdisj) x ⟨hxU, hxV⟩, fun hxV ↦ ?_⟩
    exact ((Set.ext_iff.mp hcover x).mpr trivial).resolve_right hxV
  have hU : IsClopen U := ⟨hclosed R, hUV ▸ (hclosed Rᶜ).isOpen_compl⟩
  have hU' : U = univ := (isClopen_iff.mp hU).resolve_left fun h ↦ by
    obtain ⟨x, hx⟩ := Z₀.property.1.nonempty
    exact (Set.eq_empty_iff_forall_notMem.mp h) x
      (Set.mem_biUnion (SimpleGraph.Reachable.refl Z₀) hx)
  by_contra hW
  obtain ⟨x, hx⟩ := W.property.1.nonempty
  have hxV : x ∈ V := Set.mem_biUnion hW hx
  exact (Set.eq_empty_iff_forall_notMem.mp hdisj) x ⟨hU' ▸ Set.mem_univ x, hxV⟩

/-- With finitely many irreducible components, for instance in a Noetherian space, the
component graph is connected exactly when the space is connected. -/
theorem componentGraph_connected_iff [Finite (irreducibleComponents X)] :
    (componentGraph X).Connected ↔ ConnectedSpace X :=
  ⟨connectedSpace_of_componentGraph_connected, fun _ ↦ componentGraph_connected⟩

section Maps

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- The map on irreducible components induced by a map `f` for which the closure of the image of
every irreducible component is an irreducible component: it sends a component `C` to
`closure (f '' C)`. -/
def irreducibleComponentsMap (f : X → Y)
    (hf : MapsTo (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y)) :
    irreducibleComponents X → irreducibleComponents Y :=
  hf.restrict _ _ _

@[simp]
theorem coe_irreducibleComponentsMap (f : X → Y)
    (hf : MapsTo (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y))
    (C : irreducibleComponents X) :
    (irreducibleComponentsMap f hf C : Set Y) = closure (f '' C) :=
  (rfl)

/-- The identity induces the identity on irreducible components. -/
theorem irreducibleComponentsMap_id
    (h : MapsTo (fun C ↦ closure (id '' C)) (irreducibleComponents X) (irreducibleComponents X)) :
    irreducibleComponentsMap id h = id :=
  funext fun C ↦ Subtype.ext <| by
    rw [coe_irreducibleComponentsMap, image_id, id,
      (isClosed_of_mem_irreducibleComponents _ C.property).closure_eq]

/-- If `f` and a continuous `g` send components onto components by closure of image, then so
does `g ∘ f`. -/
theorem mapsTo_closure_image_irreducibleComponents_comp {f : X → Y} {g : Y → Z}
    (hg : Continuous g)
    (hgc : MapsTo (fun C ↦ closure (g '' C)) (irreducibleComponents Y) (irreducibleComponents Z))
    (hfc : MapsTo (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y)) :
    MapsTo (fun C ↦ closure ((g ∘ f) '' C)) (irreducibleComponents X)
      (irreducibleComponents Z) := fun C hC ↦ by
  dsimp only
  rw [image_comp, ← closure_image_closure hg]
  exact hgc (hfc hC)

/-- The vertex maps of a composite of a map and a continuous map compose. -/
theorem irreducibleComponentsMap_comp {f : X → Y} {g : Y → Z} (hg : Continuous g)
    (hgc : MapsTo (fun C ↦ closure (g '' C)) (irreducibleComponents Y) (irreducibleComponents Z))
    (hfc : MapsTo (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y)) :
    irreducibleComponentsMap (g ∘ f) (mapsTo_closure_image_irreducibleComponents_comp hg hgc hfc) =
      irreducibleComponentsMap g hgc ∘ irreducibleComponentsMap f hfc :=
  funext fun C ↦ Subtype.ext <| by
    rw [coe_irreducibleComponentsMap, Function.comp_apply, coe_irreducibleComponentsMap,
      coe_irreducibleComponentsMap, closure_image_closure hg, image_comp]

/-- Adjacent irreducible components are sent to equal or adjacent components. -/
theorem componentGraph_adj_irreducibleComponentsMap {f : X → Y}
    (hf : MapsTo (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y))
    {C D : irreducibleComponents X} (h : (componentGraph X).Adj C D) :
    irreducibleComponentsMap f hf C = irreducibleComponentsMap f hf D ∨
      (componentGraph Y).Adj (irreducibleComponentsMap f hf C) (irreducibleComponentsMap f hf D) :=
  by
  refine or_iff_not_imp_left.mpr fun hne ↦ ⟨hne, ?_⟩
  obtain ⟨x, hxC, hxD⟩ := h.2
  exact ⟨f x, subset_closure (mem_image_of_mem f hxC), subset_closure (mem_image_of_mem f hxD)⟩

/-- An injective vertex map preserves adjacency. -/
theorem componentGraph_adj_irreducibleComponentsMap_of_injective {f : X → Y}
    (hf : MapsTo (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y))
    (hinj : Function.Injective (irreducibleComponentsMap f hf))
    {C D : irreducibleComponents X} (h : (componentGraph X).Adj C D) :
    (componentGraph Y).Adj (irreducibleComponentsMap f hf C) (irreducibleComponentsMap f hf D) :=
  (componentGraph_adj_irreducibleComponentsMap hf h).resolve_left (hinj.ne h.1)

/-- For a surjective generalizing map into a quasi-sober space, if closure of image is a
bijection on irreducible components, then two components are adjacent exactly when their images
are. -/
theorem componentGraph_adj_irreducibleComponentsMap_iff [QuasiSober Y] {f : X → Y}
    (hf : GeneralizingMap f) (hs : Function.Surjective f)
    (h : BijOn (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y))
    {C D : irreducibleComponents X} :
    (componentGraph Y).Adj (irreducibleComponentsMap f h.mapsTo C)
        (irreducibleComponentsMap f h.mapsTo D) ↔ (componentGraph X).Adj C D := by
  have hinj : Function.Injective (irreducibleComponentsMap f h.mapsTo) := h.bijective.1
  refine ⟨fun hadj ↦ ⟨fun hCD ↦ hadj.1 (congrArg _ hCD), ?_⟩,
    componentGraph_adj_irreducibleComponentsMap_of_injective h.mapsTo hinj⟩
  obtain ⟨y, hyC, hyD⟩ := hadj.2
  obtain ⟨x, rfl⟩ := hs y
  -- The component `C` is the full preimage of the closure of its image.
  have hpre := (hf.invOn_preimage_closure_image_irreducibleComponents h).1
  refine ⟨x, ?_, ?_⟩
  · rw [← hpre C.property]
    exact hyC
  · rw [← hpre D.property]
    exact hyD

/-- For a surjective generalizing map into a quasi-sober space, such as the base change of a
scheme along a field extension, a bijection on irreducible components by closure of image is an
isomorphism of component graphs. -/
noncomputable def componentGraphIsoOfBijOn [QuasiSober Y] {f : X → Y} (hf : GeneralizingMap f)
    (hs : Function.Surjective f)
    (h : BijOn (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y)) :
    componentGraph X ≃g componentGraph Y where
  toEquiv := h.equiv _
  map_rel_iff' := componentGraph_adj_irreducibleComponentsMap_iff hf hs h

@[simp]
theorem coe_componentGraphIsoOfBijOn_apply [QuasiSober Y] {f : X → Y} (hf : GeneralizingMap f)
    (hs : Function.Surjective f)
    (h : BijOn (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y))
    (C : irreducibleComponents X) :
    (componentGraphIsoOfBijOn hf hs h C : Set Y) = closure (f '' C) :=
  (rfl)

end Maps

end TauCeti
