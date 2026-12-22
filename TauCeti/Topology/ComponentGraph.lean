/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Topology.Irreducible
public import TauCeti.Topology.NoetherianSpace.Decomposition
public import TauCeti.Topology.Sober

import TauCeti.Topology.Connected.Basic

/-!
# The component graph of a topological space

The *component graph* `TauCeti.componentGraph X` of a topological space `X` is the simple graph
whose vertices are the irreducible components of `X`, two distinct components being adjacent
when they meet. For a Noetherian space, for instance the underlying space of a Noetherian scheme,
it is a finite graph. It records how the components of a reducible curve, such as a fibre of a
fibred surface, are glued together. When there are finitely many components, the graph is
connected exactly when the space is, and likewise for preconnectedness.

A map `f : X → Y` such that the closure of the image of every irreducible component of `X` is an
irreducible component of `Y` induces a map `irreducibleComponentsMap f hf` on vertices, compatible
with identities and with composites when the outer map is continuous. Continuous generalizing
maps between quasi-sober spaces, such as flat morphisms of schemes
(`AlgebraicGeometry.Flat.generalizingMap`) and in particular base changes along field extensions,
have this property
(`GeneralizingMap.mapsTo_closure_image_irreducibleComponents`). Adjacent components are sent to
adjacent or equal components, so an injective vertex map preserves adjacency. Even a bijective
vertex map need not reflect it: the normalization `ℙ¹ ⊔ ℙ¹ → V(xy) ⊆ ℙ²` of two meeting lines is
a bijection on components, but only the target graph has an edge. For a surjective generalizing
map into a quasi-sober space, such as the base change of a scheme along a field extension, a
bijective vertex map is an isomorphism of component graphs
(`GeneralizingMap.componentGraphIsoOfBijOn`).

## Main declarations

* `TauCeti.componentGraph`: the component graph of a topological space; its vertex type is
  finite for a Noetherian space.
* `TauCeti.componentGraph_eq_bot_iff`: it has no edges exactly when the irreducible components
  are pairwise disjoint.
* `TauCeti.connected_componentGraph_iff`: with finitely many components, the component graph is
  connected exactly when the space is.
* `TauCeti.preconnected_componentGraph_iff`: with finitely many components, the component graph
  is preconnected exactly when the space is.
* `Set.MapsTo.irreducibleComponentsMap_eq_or_componentGraph_adj`: adjacent components go to
  adjacent or equal components under the vertex map `TauCeti.irreducibleComponentsMap` from
  `TauCeti.Topology.Irreducible`.
* `Set.MapsTo.componentGraph_adj_irreducibleComponentsMap_of_injective`: an injective vertex map
  preserves adjacency.
* `GeneralizingMap.componentGraphIsoOfBijOn`: for a surjective generalizing map into a
  quasi-sober space, a bijection on components by closure of image is an isomorphism of
  component graphs.
* `GeneralizingMap.coe_componentGraphIsoOfBijOn_symm_apply`: its inverse sends a component to
  its preimage.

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
def componentGraph : SimpleGraph (irreducibleComponents X) :=
  SimpleGraph.fromRel fun Z W ↦ ((Z : Set X) ∩ W).Nonempty

variable {X}

/-- Two vertices are adjacent exactly when they are distinct and their components intersect. -/
@[simp]
theorem componentGraph_adj {Z W : irreducibleComponents X} :
    (componentGraph X).Adj Z W ↔ Z ≠ W ∧ ((Z : Set X) ∩ W).Nonempty := by
  rw [componentGraph, SimpleGraph.fromRel_adj, inter_comm (W : Set X) Z, or_self]

/-- The component graph has no edges exactly when the irreducible components are pairwise
disjoint, for instance when the space is irreducible. -/
theorem componentGraph_eq_bot_iff :
    componentGraph X = ⊥ ↔ (irreducibleComponents X).PairwiseDisjoint id := by
  rw [SimpleGraph.eq_bot_iff_forall_not_adj, Set.pairwiseDisjoint_iff]
  refine ⟨fun h Z hZ W hW hne ↦ ?_, fun h Z W hadj ↦ ?_⟩
  · by_contra hZW
    exact h ⟨Z, hZ⟩ ⟨W, hW⟩ (componentGraph_adj.mpr
      ⟨fun he ↦ hZW (congrArg Subtype.val he), hne⟩)
  · exact hadj.ne (Subtype.ext (h Z.property W.property (componentGraph_adj.mp hadj).2))

/-- If the component graph is preconnected, then so is the space. -/
theorem _root_.SimpleGraph.Preconnected.preconnectedSpace_of_componentGraph
    (h : (componentGraph X).Preconnected) :
    PreconnectedSpace X := by
  refine ⟨?_⟩
  rw [← sUnion_irreducibleComponents, sUnion_eq_iUnion]
  refine IsPreconnected.iUnion_of_reflTransGen
    (fun Z ↦ Z.property.1.isPreirreducible.isPreconnected) fun Z W ↦ ?_
  exact Relation.ReflTransGen.mono (fun _ _ hadj ↦ (componentGraph_adj.mp hadj).2) Z W
    ((SimpleGraph.reachable_iff_reflTransGen Z W).mp (h Z W))

/-- If the component graph is connected, then so is the space. -/
theorem _root_.SimpleGraph.Connected.connectedSpace_of_componentGraph
    (h : (componentGraph X).Connected) :
    ConnectedSpace X :=
  have := h.preconnected.preconnectedSpace_of_componentGraph
  { toNonempty := nonempty_irreducibleComponents_iff.mp h.nonempty }

/-- With finitely many irreducible components, a preconnected space has a preconnected component
graph. -/
theorem preconnected_componentGraph [Finite (irreducibleComponents X)] [PreconnectedSpace X] :
    (componentGraph X).Preconnected := by
  refine fun Z W ↦ (SimpleGraph.reachable_iff_reflTransGen Z W).mpr ?_
  have hconn : IsPreconnected (⋃ C : irreducibleComponents X, (C : Set X)) := by
    rw [← sUnion_eq_iUnion, sUnion_irreducibleComponents]
    exact isPreconnected_univ
  have hchain := (isPreconnected_iUnion_iff_reflTransGen
    (R := (componentGraph X).Adj) (locallyFinite_of_finite _)
    (fun C ↦ isClosed_of_mem_irreducibleComponents _ C.property)
    (fun C ↦ C.property.1.isPreirreducible.isPreconnected) (fun C ↦ C.property.1.nonempty)
    (fun _ _ hne ↦ by simp [componentGraph_adj, hne])).mp hconn Z W
  exact hchain.mono (fun _ _ h ↦ h.2) Z W

/-- With finitely many irreducible components, a connected space has a connected component
graph. -/
theorem connected_componentGraph [Finite (irreducibleComponents X)] [ConnectedSpace X] :
    (componentGraph X).Connected :=
  have : Nonempty (irreducibleComponents X) := nonempty_irreducibleComponents_iff.mpr inferInstance
  ⟨preconnected_componentGraph⟩

/-- With finitely many irreducible components, for instance in a Noetherian space, the
component graph is preconnected exactly when the space is preconnected. -/
theorem preconnected_componentGraph_iff [Finite (irreducibleComponents X)] :
    (componentGraph X).Preconnected ↔ PreconnectedSpace X :=
  ⟨fun h ↦ h.preconnectedSpace_of_componentGraph, fun _ ↦ preconnected_componentGraph⟩

/-- With finitely many irreducible components, for instance in a Noetherian space, the
component graph is connected exactly when the space is connected. -/
theorem connected_componentGraph_iff [Finite (irreducibleComponents X)] :
    (componentGraph X).Connected ↔ ConnectedSpace X :=
  ⟨fun h ↦ h.connectedSpace_of_componentGraph, fun _ ↦ connected_componentGraph⟩

section Maps

variable {Y : Type*} [TopologicalSpace Y]

/-- Adjacent irreducible components are sent to equal or adjacent components. -/
theorem _root_.Set.MapsTo.irreducibleComponentsMap_eq_or_componentGraph_adj {f : X → Y}
    (hf : MapsTo (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y))
    {C D : irreducibleComponents X} (h : (componentGraph X).Adj C D) :
    irreducibleComponentsMap f hf C = irreducibleComponentsMap f hf D ∨
      (componentGraph Y).Adj (irreducibleComponentsMap f hf C) (irreducibleComponentsMap f hf D) :=
  by
  refine or_iff_not_imp_left.mpr fun hne ↦ componentGraph_adj.mpr ⟨hne, ?_⟩
  obtain ⟨x, hxC, hxD⟩ := (componentGraph_adj.mp h).2
  simp only [coe_irreducibleComponentsMap]
  exact ⟨f x, subset_closure (mem_image_of_mem f hxC), subset_closure (mem_image_of_mem f hxD)⟩

/-- An injective vertex map preserves adjacency. -/
theorem _root_.Set.MapsTo.componentGraph_adj_irreducibleComponentsMap_of_injective {f : X → Y}
    (hf : MapsTo (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y))
    (hinj : Function.Injective (irreducibleComponentsMap f hf))
    {C D : irreducibleComponents X} (h : (componentGraph X).Adj C D) :
    (componentGraph Y).Adj (irreducibleComponentsMap f hf C) (irreducibleComponentsMap f hf D) :=
  (hf.irreducibleComponentsMap_eq_or_componentGraph_adj h).resolve_left (hinj.ne h.ne)

/-- For a surjective generalizing map into a quasi-sober space, if closure of image is a
bijection on irreducible components, then two components are adjacent exactly when their images
are. -/
theorem _root_.GeneralizingMap.componentGraph_adj_irreducibleComponentsMap_iff
    [QuasiSober Y] {f : X → Y}
    (hf : GeneralizingMap f) (hs : Function.Surjective f)
    (h : BijOn (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y))
    {C D : irreducibleComponents X} :
    (componentGraph Y).Adj (irreducibleComponentsMap f h.mapsTo C)
        (irreducibleComponentsMap f h.mapsTo D) ↔ (componentGraph X).Adj C D := by
  refine ⟨fun hadj ↦ componentGraph_adj.mpr ⟨fun hCD ↦ hadj.ne (congrArg _ hCD), ?_⟩,
    h.mapsTo.componentGraph_adj_irreducibleComponentsMap_of_injective
      h.bijective_irreducibleComponentsMap.injective⟩
  obtain ⟨y, hyC, hyD⟩ := (componentGraph_adj.mp hadj).2
  simp only [coe_irreducibleComponentsMap] at hyC hyD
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
noncomputable def _root_.GeneralizingMap.componentGraphIsoOfBijOn [QuasiSober Y] {f : X → Y}
    (hf : GeneralizingMap f)
    (hs : Function.Surjective f)
    (h : BijOn (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y)) :
    componentGraph X ≃g componentGraph Y :=
  RelIso.ofBijective (irreducibleComponentsMap f h.mapsTo) h.bijective_irreducibleComponentsMap
    (fun _ _ ↦ hf.componentGraph_adj_irreducibleComponentsMap_iff hs h)

/-- The graph isomorphism sends each component to the closure of its image. -/
@[simp]
theorem _root_.GeneralizingMap.coe_componentGraphIsoOfBijOn_apply [QuasiSober Y] {f : X → Y}
    (hf : GeneralizingMap f)
    (hs : Function.Surjective f)
    (h : BijOn (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y))
    (C : irreducibleComponents X) :
    (hf.componentGraphIsoOfBijOn hs h C : Set Y) = closure (f '' C) := by
  simp [GeneralizingMap.componentGraphIsoOfBijOn]

/-- The inverse graph isomorphism sends each component to its preimage. -/
@[simp]
theorem _root_.GeneralizingMap.coe_componentGraphIsoOfBijOn_symm_apply [QuasiSober Y]
    {f : X → Y} (hf : GeneralizingMap f)
    (hs : Function.Surjective f)
    (h : BijOn (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y))
    (D : irreducibleComponents Y) :
    ((hf.componentGraphIsoOfBijOn hs h).symm D : Set X) = f ⁻¹' D := by
  conv_rhs => rw [← (hf.componentGraphIsoOfBijOn hs h).apply_symm_apply D,
    GeneralizingMap.coe_componentGraphIsoOfBijOn_apply]
  exact ((hf.invOn_preimage_closure_image_irreducibleComponents h).1 (Subtype.property _)).symm

end Maps

end TauCeti
