/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.Inseparable

/-!
# Generalizing maps, images and closures

A map is *generalizing* when generalizations lift along it. For a continuous generalizing map, the
preimage of the closure of a point is the closure of the preimage of the point. For open maps,
`IsOpenMap.preimage_closure_eq_closure_preimage` gives this for every set.

## Main results

* `GeneralizingMap.image_eq_univ`: a set stable under generalization maps onto the target
  if it contains a point over a common specialization of all target points.
* `GeneralizingMap.image_eq_univ_of_isOpen` gives the open-set case.
* `GeneralizingMap.exists_mem_image_eq_univ`: for any topological basis, every neighborhood
  of such a point contains a basis neighborhood that maps onto the target.

* `GeneralizingMap.preimage_closure_singleton`: the preimage of the closure of a point is the
  closure of its fibre.

## References

* The Stacks project, [Tag 0060](https://stacks.math.columbia.edu/tag/0060).
-/

public section

/-- For a continuous generalizing map, the preimage of the closure of a point is the closure of the
fibre over that point. -/
theorem GeneralizingMap.preimage_closure_singleton {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : GeneralizingMap f) (hc : Continuous f) (y : Y) :
    f ⁻¹' closure {y} = closure (f ⁻¹' {y}) := by
  refine Set.Subset.antisymm (fun z hz ↦ ?_) (hc.closure_preimage_subset {y})
  -- `GeneralizingMap f` says by definition that generalizations of `f z` lift along `f`.
  obtain ⟨z', hz', rfl⟩ := hf (specializes_iff_mem_closure.2 (Set.mem_preimage.1 hz))
  exact hz'.mem_closed isClosed_closure
    (subset_closure (Set.mem_preimage.2 (Set.mem_singleton _)))

namespace GeneralizingMap

open Topology TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- A generalizing map sends a set stable under generalization onto the target if the set
contains a point over a common specialization of all target points. -/
theorem image_eq_univ (hf : GeneralizingMap f) {s : Set X} (hs : StableUnderGeneralization s)
    {x : X} (hxs : x ∈ s) (hx : ∀ y, y ⤳ f x) : f '' s = Set.univ :=
  Set.eq_univ_of_forall fun y ↦
    hf.stableUnderGeneralization_image hs (hx y) (Set.mem_image_of_mem f hxs)

/-- Every open set containing a point over a common specialization of all target points
maps onto the target under a generalizing map. -/
theorem image_eq_univ_of_isOpen (hf : GeneralizingMap f) {x : X} (hx : ∀ y, y ⤳ f x)
    {U : Set X} (hU : IsOpen U) (hxU : x ∈ U) : f '' U = Set.univ :=
  hf.image_eq_univ hU.stableUnderGeneralization hxU hx

/-- For a generalizing map and a topological basis, every neighborhood of a point over a
common specialization of all target points contains a basis neighborhood with full image. -/
theorem exists_mem_image_eq_univ (hf : GeneralizingMap f) {B : Set (Set X)}
    (hb : IsTopologicalBasis B) {x : X} (hx : ∀ y, y ⤳ f x) {V : Set X} (hV : V ∈ 𝓝 x) :
    ∃ U ∈ B, x ∈ U ∧ U ⊆ V ∧ f '' U = Set.univ := by
  obtain ⟨U, hU, hxU, hUV⟩ := hb.mem_nhds_iff.mp hV
  exact ⟨U, hU, hxU, hUV, hf.image_eq_univ_of_isOpen hx (hb.isOpen hU) hxU⟩

end GeneralizingMap
