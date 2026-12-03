/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Topology.NoetherianSpace
public import TauCeti.Topology.Sober

/-!
# The component graph of a topological space

The *component graph* `TauCeti.componentGraph X` of a topological space `X` is the simple graph
whose vertices are the irreducible components of `X`, two distinct components being adjacent
when they meet. For a scheme it is the component dual graph: for two lines meeting in a point it
is a single edge, for two disjoint lines it has two vertices and no edge, and an irreducible
scheme has one vertex. It forgets the multiplicity and the number of intersection points, and
has no loops. When `X` is Noetherian, for instance a Noetherian scheme, the graph is finite.

A map `f : X → Y` that sends the closure of the image of every irreducible component of `X` to
an irreducible component of `Y` induces a map of vertices `TauCeti.componentMap`, compatible with
identities and composites of continuous maps
(`Set.MapsTo.closure_image_comp_irreducibleComponents`). Adjacent components go to adjacent or equal
components. An injective vertex map is therefore a graph homomorphism, but even a bijective one
need not reflect adjacency: the normalization of two lines meeting in a point is bijective on
components, but its source, two disjoint lines, has no edge while its target has one.

For a continuous generalizing map between quasi-sober spaces, such as a flat morphism of schemes
(`AlgebraicGeometry.Flat.generalizingMap`) and in particular the projection `X_K → X` of a base
change along a field extension `K/k`, every component is sent to a component
(`GeneralizingMap.mapsTo_closure_image_irreducibleComponents`). If such a map is
surjective and bijective on components, it reflects adjacency as well, so it induces an
isomorphism of component graphs (`GeneralizingMap.componentGraphIso`): the preimage of a target
component is the unique source component over it.

Finally, a space with finitely many irreducible components is connected if and only if its
component graph is connected (`TauCeti.connected_componentGraph_iff`). Without finiteness this
fails: the irreducible components of the interval `[0, 1]` are its points, which are pairwise
disjoint.

## Main definitions

* `TauCeti.componentGraph X`: the simple graph on the irreducible components of `X`, with
  distinct components adjacent when they meet.
* `TauCeti.componentMap f hf`: the map `C ↦ closure (f '' C)` on irreducible components.
* `TauCeti.componentGraphHom f hf hinj`: an injective vertex map as a graph homomorphism.
* `GeneralizingMap.componentGraphIso`: the graph isomorphism induced by a surjective
  generalizing map that is bijective on irreducible components.

## Main results

* `TauCeti.componentGraph_adj`: adjacency is distinctness together with nonempty intersection.
* `TauCeti.componentGraph_adj_componentMap_or_eq`: adjacent components are sent to adjacent or
  equal components.
* `TauCeti.preconnected_componentGraph_iff` and `TauCeti.connected_componentGraph_iff`: with
  finitely many irreducible components, the space is (pre)connected exactly when its component
  graph is.

## References

* S. Schröer, *There is no Enriques surface over the integers*, Ann. of Math. 197 (2023), §1
  (the dual graph of the irreducible components).
-/

public section

open Set Function

/-! ### Irreducible components under closure of image -/

section ClosureImage

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The identity sends every irreducible component to itself by closure of image. -/
theorem Set.mapsTo_closure_image_id_irreducibleComponents :
    MapsTo (fun C ↦ closure (id '' C)) (irreducibleComponents X) (irreducibleComponents X) :=
  fun C hC ↦ by simpa [(isClosed_of_mem_irreducibleComponents C hC).closure_eq] using hC

/-- If `f` and a continuous `g` send the closure of the image of every irreducible component to an
irreducible component, then so does `g ∘ f`. -/
theorem Set.MapsTo.closure_image_comp_irreducibleComponents {f : X → Y} {g : Y → Z}
    (hgc : MapsTo (fun C ↦ closure (g '' C)) (irreducibleComponents Y) (irreducibleComponents Z))
    (hfc : MapsTo (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y))
    (hg : Continuous g) :
    MapsTo (fun C ↦ closure ((g ∘ f) '' C)) (irreducibleComponents X)
      (irreducibleComponents Z) := fun C hC ↦ by
  simpa only [image_comp, closure_image_closure hg] using hgc (hfc hC)

/-- A continuous generalizing map between quasi-sober spaces, such as a flat morphism of schemes,
sends the closure of the image of every irreducible component of its source to an irreducible
component of its target. -/
theorem GeneralizingMap.mapsTo_closure_image_irreducibleComponents [QuasiSober X] [QuasiSober Y]
    {f : X → Y} (hf : GeneralizingMap f) (hc : Continuous f) :
    MapsTo (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y) := by
  intro C hC
  have hξ := hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C hC)
  have hgen : hC.1.genericPoint ∈ genericPoints X := by
    simpa [genericPoints, hξ.def] using hC
  simpa [genericPoints, (hξ.image hc).def] using hf.mapsTo_genericPoints hc hgen

end ClosureImage

namespace TauCeti

variable (X : Type*) [TopologicalSpace X]

/-- The *component graph* of a topological space `X`: its vertices are the irreducible components
of `X`, and two distinct components are adjacent when they intersect. -/
def componentGraph : SimpleGraph (irreducibleComponents X) where
  Adj C D := C ≠ D ∧ ((C : Set X) ∩ D).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, inter_comm (α := X) _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

variable {X}

@[simp]
theorem componentGraph_adj {C D : irreducibleComponents X} :
    (componentGraph X).Adj C D ↔ C ≠ D ∧ ((C : Set X) ∩ D).Nonempty :=
  Iff.rfl

/-- A Noetherian space has finitely many irreducible components, so its component graph is
finite. -/
instance _root_.TopologicalSpace.NoetherianSpace.instFiniteIrreducibleComponents
    [TopologicalSpace.NoetherianSpace X] : Finite (irreducibleComponents X) :=
  TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.to_subtype

/-- Two irreducible components that meet are equal or adjacent in the component graph. -/
theorem componentGraph_adj_or_eq_of_nonempty_inter {C D : irreducibleComponents X}
    (h : ((C : Set X) ∩ D).Nonempty) : (componentGraph X).Adj C D ∨ C = D := by
  by_cases hCD : C = D
  · exact .inr hCD
  · exact .inl ⟨hCD, h⟩

/-! ### Maps on irreducible components -/

section Maps

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- The map on irreducible components induced by a map `f : X → Y` sending the closure of the
image of every irreducible component of `X` to an irreducible component of `Y`: it is
`C ↦ closure (f '' C)`. -/
def componentMap (f : X → Y)
    (hf : MapsTo (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y)) :
    irreducibleComponents X → irreducibleComponents Y :=
  hf.restrict

@[simp]
theorem coe_componentMap (f : X → Y)
    (hf : MapsTo (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y))
    (C : irreducibleComponents X) :
    (componentMap f hf C : Set Y) = closure (f '' C) :=
  (rfl)

/-- The identity induces the identity on irreducible components. -/
@[simp]
theorem componentMap_id
    (h : MapsTo (fun C ↦ closure (id '' C)) (irreducibleComponents X) (irreducibleComponents X)) :
    componentMap id h = id :=
  funext fun C ↦ Subtype.ext <| by
    simp [(isClosed_of_mem_irreducibleComponents _ C.property).closure_eq]

/-- The map on irreducible components induced by a composite with a continuous map is the
composite of the induced maps. -/
theorem componentMap_comp {f : X → Y} {g : Y → Z} (hg : Continuous g)
    (hgc : MapsTo (fun C ↦ closure (g '' C)) (irreducibleComponents Y) (irreducibleComponents Z))
    (hfc : MapsTo (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y))
    (h : MapsTo (fun C ↦ closure ((g ∘ f) '' C)) (irreducibleComponents X)
      (irreducibleComponents Z)) :
    componentMap (g ∘ f) h = componentMap g hgc ∘ componentMap f hfc :=
  funext fun C ↦ Subtype.ext <| by
    simp only [coe_componentMap, Function.comp_apply, closure_image_closure hg, image_image]

/-- A map sends adjacent irreducible components to adjacent or equal ones. -/
theorem componentGraph_adj_componentMap_or_eq (f : X → Y)
    (hf : MapsTo (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y))
    {C D : irreducibleComponents X} (h : (componentGraph X).Adj C D) :
    (componentGraph Y).Adj (componentMap f hf C) (componentMap f hf D) ∨
      componentMap f hf C = componentMap f hf D := by
  obtain ⟨x, hxC, hxD⟩ := h.2
  exact componentGraph_adj_or_eq_of_nonempty_inter
    ⟨f x, subset_closure (mem_image_of_mem f hxC), subset_closure (mem_image_of_mem f hxD)⟩

/-- A map that is injective on irreducible components induces a homomorphism of component
graphs. -/
def componentGraphHom (f : X → Y)
    (hf : MapsTo (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y))
    (hinj : Injective (componentMap f hf)) : componentGraph X →g componentGraph Y where
  toFun := componentMap f hf
  map_rel' h := (componentGraph_adj_componentMap_or_eq f hf h).resolve_right (hinj.ne h.1)

@[simp]
theorem coe_componentGraphHom (f : X → Y)
    (hf : MapsTo (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y))
    (hinj : Injective (componentMap f hf)) :
    ⇑(componentGraphHom f hf hinj) = componentMap f hf :=
  (rfl)

end Maps

/-! ### Connectedness -/

section Connected

/-- If an irreducible component meets a component reachable from `C` in the component graph, it
is itself reachable from `C`. -/
theorem componentGraph_reachable_of_nonempty_inter {C D E : irreducibleComponents X}
    (hD : (componentGraph X).Reachable C D) (h : ((D : Set X) ∩ E).Nonempty) :
    (componentGraph X).Reachable C E :=
  (componentGraph_adj_or_eq_of_nonempty_inter h).elim (fun hDE ↦ hD.trans hDE.reachable)
    (· ▸ hD)

/-- If the component graph of `X` is preconnected, then `X` is preconnected. -/
theorem preconnectedSpace_of_preconnected_componentGraph
    (h : (componentGraph X).Preconnected) : PreconnectedSpace X := by
  refine preconnectedSpace_iff_clopen.mpr fun U hU ↦
    or_iff_not_imp_left.mpr fun hne ↦ eq_univ_of_forall fun y ↦ ?_
  obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hne
  let Cx : irreducibleComponents X :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  let Cy : irreducibleComponents X :=
    ⟨irreducibleComponent y, irreducibleComponent_mem_irreducibleComponents y⟩
  -- Each irreducible component is preconnected, so it lies in the clopen set `U` as soon as it
  -- meets it; this propagates along the edges of the component graph.
  have hsub : ∀ D : irreducibleComponents X, ((D : Set X) ∩ U).Nonempty → (D : Set X) ⊆ U :=
    fun D hD ↦ D.property.1.2.isPreconnected.subset_isClopen hU hD
  have key : ∀ D, Relation.ReflTransGen (componentGraph X).Adj Cx D → (D : Set X) ⊆ U := by
    intro D hD
    induction hD with
    | refl => exact hsub Cx ⟨x, mem_irreducibleComponent, hx⟩
    | tail _ hadj ih =>
      obtain ⟨z, hzb, hzc⟩ := hadj.2
      exact hsub _ ⟨z, hzc, ih hzb⟩
  exact key Cy ((SimpleGraph.reachable_iff_reflTransGen Cx Cy).mp (h Cx Cy))
    mem_irreducibleComponent

/-- In a preconnected space with finitely many irreducible components, the component graph is
preconnected. -/
theorem preconnected_componentGraph [PreconnectedSpace X] [Finite (irreducibleComponents X)] :
    (componentGraph X).Preconnected := by
  intro C D
  -- The union `A` of the components reachable from `C` and the union `B` of the others are
  -- closed, being finite unions of closed sets, and they partition `X`. Hence `A` is clopen.
  let A := ⋃ E : {E // (componentGraph X).Reachable C E}, (E.val : Set X)
  let B := ⋃ E : {E // ¬ (componentGraph X).Reachable C E}, (E.val : Set X)
  have hclosed : ∀ E : irreducibleComponents X, IsClosed (E : Set X) :=
    fun E ↦ isClosed_of_mem_irreducibleComponents _ E.property
  have hcompl : Aᶜ = B := by
    ext x
    constructor
    · intro hx
      let E : irreducibleComponents X :=
        ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
      exact mem_iUnion.mpr ⟨⟨E, fun hE ↦ hx (mem_iUnion.mpr ⟨⟨E, hE⟩, mem_irreducibleComponent⟩)⟩,
        mem_irreducibleComponent⟩
    · intro hx hxA
      obtain ⟨⟨E, hE⟩, hxE⟩ := mem_iUnion.mp hx
      obtain ⟨⟨F, hF⟩, hxF⟩ := mem_iUnion.mp hxA
      exact hE (componentGraph_reachable_of_nonempty_inter hF ⟨x, hxF, hxE⟩)
  have hA : IsClopen A := ⟨isClosed_iUnion_of_finite fun E ↦ hclosed E.val, by
    rw [← isClosed_compl_iff, hcompl]
    exact isClosed_iUnion_of_finite fun E ↦ hclosed E.val⟩
  obtain ⟨c, hc⟩ := IsIrreducible.nonempty C.property.1
  have hAuniv : A = univ := (isClopen_iff.mp hA).resolve_left
    (Nonempty.ne_empty ⟨c, mem_iUnion.mpr ⟨⟨C, .refl C⟩, hc⟩⟩)
  by_contra hCD
  obtain ⟨d, hd⟩ := IsIrreducible.nonempty D.property.1
  have hdB : d ∈ B := mem_iUnion.mpr ⟨⟨D, hCD⟩, hd⟩
  rw [← hcompl, hAuniv] at hdB
  exact hdB (mem_univ d)

/-- A space with finitely many irreducible components is preconnected exactly when its component
graph is preconnected. -/
theorem preconnected_componentGraph_iff [Finite (irreducibleComponents X)] :
    (componentGraph X).Preconnected ↔ PreconnectedSpace X :=
  ⟨preconnectedSpace_of_preconnected_componentGraph, fun _ ↦ preconnected_componentGraph⟩

/-- A space with finitely many irreducible components is connected exactly when its component
graph is connected. -/
theorem connected_componentGraph_iff [Finite (irreducibleComponents X)] :
    (componentGraph X).Connected ↔ ConnectedSpace X := by
  have hne : Nonempty (irreducibleComponents X) ↔ Nonempty X :=
    ⟨fun ⟨C⟩ ↦ ⟨(IsIrreducible.nonempty C.property.1).some⟩,
      fun ⟨x⟩ ↦ ⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩⟩⟩
  refine ⟨fun h ↦ ?_, fun _ ↦ have := hne.mpr inferInstance; ⟨preconnected_componentGraph⟩⟩
  have := preconnectedSpace_of_preconnected_componentGraph h.preconnected
  exact { toNonempty := hne.mp h.nonempty }

end Connected

end TauCeti

/-! ### Generalizing maps -/

section Generalizing

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A surjective generalizing map `f` into a quasi-sober space that maps the irreducible
components of its source bijectively onto those of its target by `C ↦ closure (f '' C)` induces
an isomorphism of component graphs. This applies to the projection `X_K → X` of a base change
along a field extension: it is flat and surjective. -/
noncomputable def GeneralizingMap.componentGraphIso [QuasiSober Y] {f : X → Y}
    (hf : GeneralizingMap f) (hsurj : Surjective f)
    (h : BijOn (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y)) :
    TauCeti.componentGraph X ≃g TauCeti.componentGraph Y where
  toEquiv := BijOn.equiv _ h
  map_rel_iff' {C D} := by
    -- The preimage of the component `closure (f '' C)` is `C`.
    have hpre : ∀ E : irreducibleComponents X, f ⁻¹' closure (f '' E) = E :=
      fun E ↦ (hf.invOn_preimage_closure_image_irreducibleComponents h).1 E.property
    refine and_congr (BijOn.equiv _ h).injective.ne_iff ⟨?_, ?_⟩
    · rintro ⟨y, hyC, hyD⟩
      obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨x, (hpre C).subset hyC, (hpre D).subset hyD⟩
    · rintro ⟨x, hxC, hxD⟩
      exact ⟨f x, subset_closure (mem_image_of_mem f hxC),
        subset_closure (mem_image_of_mem f hxD)⟩

@[simp]
theorem GeneralizingMap.coe_componentGraphIso_apply [QuasiSober Y] {f : X → Y}
    (hf : GeneralizingMap f) (hsurj : Surjective f)
    (h : BijOn (fun C ↦ closure (f '' C)) (irreducibleComponents X) (irreducibleComponents Y))
    (C : irreducibleComponents X) :
    (hf.componentGraphIso hsurj h C : Set Y) = closure (f '' C) :=
  (rfl)

end Generalizing
