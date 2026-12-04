/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CategoryTheory.Groupoid.Basic

/-!
# Topological essential equivalences

A functor `F : C ⥤ D` between categories whose objects and total arrows carry topologies is a
topological essential equivalence (`CategoryTheory.Functor.IsTopologicalEssentialEquivalence`), in
the sense of Moerdijk and Mrčun, when it is

* full in the topological sense (`CategoryTheory.Functor.IsTopologicallyFull`): it is full and
  continuous on objects, and the total arrows of `C` carry the topology induced by
  `a ↦ (F a, a.left, a.right)`, so that, when `F` is also faithful, they are the fibre product of
  the arrows of `D` with `C × C` over `D × D`;
* essentially surjective in the topological sense
  (`CategoryTheory.Functor.IsTopologicallyEssSurj`): every object `y` of `D` has a neighbourhood
  on which an object `c y'` of `C` and an arrow `F (c y') ⟶ y'` of `D` can be chosen continuously
  at `y`.

Moerdijk and Mrčun also ask `F` to be faithful; this predicate does not include it.

For a Lie groupoid essential equivalence, the second condition comes from the surjective
submersion `(x, g) ↦ t g` defined on pairs of an object `x` and an arrow `g` out of `F x`.
When the target map of `D` is a local homeomorphism, as for an étale groupoid, the continuous local
choices exist as soon as `F` is essentially surjective and its object map is a local
homeomorphism (`CategoryTheory.Functor.isTopologicallyEssSurj_of_isLocalHomeomorph`).

## References

* I. Moerdijk and J. Mrčun, *Introduction to foliations and Lie groupoids*, Cambridge Stud. Adv.
  Math. 91, Cambridge University Press (2003), Chapter 5.
* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2.
-/

public section

open CategoryTheory Filter Topology

namespace CategoryTheory.Functor

variable {C D : Type*} [Category C] [Category D] [TopologicalSpace C] [TopologicalSpace D]
  [TopologicalSpace (Quiver.Total C)] [TopologicalSpace (Quiver.Total D)]

/-- A functor is *topologically full* when it is full and continuous on objects, and the total
arrows of its source carry the topology induced by `a ↦ (F a, a.left, a.right)`. -/
structure IsTopologicallyFull (F : C ⥤ D) : Prop where
  /-- The functor is full. -/
  full : F.Full
  /-- Continuity of the object map. -/
  continuous_obj : Continuous F.obj
  /-- The arrow topology of the source is induced by the image arrow and the two endpoints. -/
  isInducing : IsInducing fun a : Quiver.Total C ↦ (F.toPrefunctor.mapTotal a, a.left, a.right)

/-- A functor is *topologically essentially surjective* when near every object `y` of the target
one can choose an object `c y'` of the source and an arrow `α y' : F (c y') ⟶ y'`, both continuous
at `y`. -/
structure IsTopologicallyEssSurj (F : C ⥤ D) : Prop where
  /-- Continuous local choices of a preimage object and of an arrow from its image. -/
  exists_local_section : ∀ y : D, ∃ (c : D → C) (α : D → Quiver.Total D), ContinuousAt c y ∧
    ContinuousAt α y ∧ ∀ᶠ y' in 𝓝 y, (α y').left = F.obj (c y') ∧ (α y').right = y'

/-- A functor is a *topological essential equivalence* when it is topologically full and
topologically essentially surjective. Faithfulness, which Moerdijk and Mrčun also ask for, is not
included. -/
structure IsTopologicalEssentialEquivalence (F : C ⥤ D) : Prop
    extends F.IsTopologicallyFull, F.IsTopologicallyEssSurj

omit [TopologicalSpace (Quiver.Total C)] in
/-- **Essential surjectivity along a local homeomorphism is topological.** Let `D` be a
topological groupoid whose target map is a local homeomorphism, and `F : C ⥤ D` an essentially
surjective functor whose object map is a local homeomorphism. Then `F` is topologically
essentially surjective. -/
theorem isTopologicallyEssSurj_of_isLocalHomeomorph [IsGroupoid D]
    [TauCeti.IsTopologicalGroupoid D]
    (ht : IsLocalHomeomorph (Quiver.Total.right : Quiver.Total D → D)) {F : C ⥤ D} [F.EssSurj]
    (hFo : IsLocalHomeomorph F.obj) : F.IsTopologicallyEssSurj := by
  refine ⟨fun y ↦ ?_⟩
  -- A local inverse `φ.symm` of the target through an arrow `F x ⟶ y` gives arrows into objects
  -- near `y`; their sources stay near `F x`, where a local inverse `ψ.symm` of `F.obj` lifts them.
  obtain ⟨φ, hgφ, hφ⟩ := ht ⟨F.obj (F.objPreimage y), y, (F.objObjPreimageIso y).hom⟩
  obtain ⟨ψ, hxψ, hψ⟩ := hFo (F.objPreimage y)
  have hy : y ∈ φ.target := by
    have := φ.map_source hgφ
    rw [← hφ] at this
    exact this
  have hτ : ContinuousAt (fun y' ↦ (φ.symm y').left) y :=
    TauCeti.IsTopologicalGroupoid.continuous_source.continuousAt.comp (φ.continuousAt_symm hy)
  have hτy : (φ.symm y).left ∈ ψ.target := by
    have := φ.left_inv hgφ
    rw [← hφ] at this
    rw [this]
    have := ψ.map_source hxψ
    rw [← hψ] at this
    exact this
  refine ⟨fun y' ↦ ψ.symm (φ.symm y').left, φ.symm,
    (ψ.continuousAt_symm hτy).comp (f := fun y' ↦ (φ.symm y').left) hτ,
    φ.continuousAt_symm hy, ?_⟩
  filter_upwards [hτ.preimage_mem_nhds (ψ.open_target.mem_nhds hτy),
    φ.open_target.mem_nhds hy] with y' hy'ψ hy'φ
  refine ⟨?_, ?_⟩
  · rw [hψ]
    exact (ψ.right_inv hy'ψ).symm
  · have := φ.right_inv hy'φ
    rw [← hφ] at this
    exact this

end CategoryTheory.Functor
