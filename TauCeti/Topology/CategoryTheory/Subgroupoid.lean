/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import TauCeti.Topology.CategoryTheory.Functor.Groupoid

/-!
# Subspace topologies on subgroupoids

A subgroupoid inherits the object and total-arrow topologies of its ambient groupoid.
Its total arrows are homeomorphic to the subset of ambient arrows belonging to the subgroupoid.
With these topologies it is again a topological groupoid, and its source fibres have precisely
the topology inherited from the corresponding source slices in the ambient arrow space.
-/

public section

open Topology Set

namespace CategoryTheory.Subgroupoid

variable {C : Type*} [Groupoid C] [TopologicalSpace (Quiver.Total C)]

omit [TopologicalSpace (Quiver.Total C)] in
/-- The object inclusion of a subgroupoid is a homeomorphism exactly when the subgroupoid
contains every object. -/
theorem isHomeomorph_obj_hom_iff [TopologicalSpace C] (S : Subgroupoid C) :
    IsHomeomorph S.hom.obj ↔ S.IsWide := by
  have he : IsEmbedding S.hom.obj := IsEmbedding.subtypeVal
  have hr : range S.hom.obj = S.objs := Subtype.range_coe
  rw [isHomeomorph_iff_isEmbedding_surjective, and_iff_right he, ← Set.range_eq_univ, hr,
    S.isWide_iff_objs_eq_univ]

/-- The total arrows of a subgroupoid carry the topology induced by inclusion in the ambient
total arrow space. -/
instance instTopologicalSpaceTotal (S : Subgroupoid C) : TopologicalSpace (Quiver.Total S.objs) :=
  .induced S.hom.toPrefunctor.mapTotal inferInstance

/-- The total arrows of a subgroupoid are homeomorphic to its ambient arrow subset. -/
def totalHomeomorph (S : Subgroupoid C) :
    Quiver.Total S.objs ≃ₜ {a : Quiver.Total C // a.hom ∈ S.arrows a.left a.right} where
  toFun a := ⟨S.hom.toPrefunctor.mapTotal a, a.hom.property⟩
  invFun a := ⟨⟨a.val.left, S.mem_objs_of_src a.property⟩,
    ⟨a.val.right, S.mem_objs_of_tgt a.property⟩, ⟨a.val.hom, a.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom.subtype_mk _
  continuous_invFun := continuous_induced_rng.mpr continuous_subtypeVal

@[simp]
theorem coe_totalHomeomorph_apply (S : Subgroupoid C) (a : Quiver.Total S.objs) :
    (S.totalHomeomorph a).val = S.hom.toPrefunctor.mapTotal a :=
  (rfl)

@[simp]
theorem mapTotal_totalHomeomorph_symm (S : Subgroupoid C)
    (a : {a : Quiver.Total C // a.hom ∈ S.arrows a.left a.right}) :
    S.hom.toPrefunctor.mapTotal (S.totalHomeomorph.symm a) = a.val :=
  (rfl)

/-- Inclusion of a subgroupoid embeds its total arrows into the ambient arrow space. -/
theorem isEmbedding_mapTotal_hom (S : Subgroupoid C) : IsEmbedding S.hom.toPrefunctor.mapTotal :=
  IsEmbedding.subtypeVal.comp S.totalHomeomorph.isEmbedding

/-- A subgroupoid whose arrows form an open subset of the ambient arrow space is an open
subgroupoid: inclusion is an open embedding of its total arrows. -/
theorem isOpenEmbedding_mapTotal_hom (S : Subgroupoid C)
    (hS : IsOpen {a : Quiver.Total C | a.hom ∈ S.arrows a.left a.right}) :
    IsOpenEmbedding S.hom.toPrefunctor.mapTotal :=
  hS.isOpenEmbedding_subtypeVal.comp S.totalHomeomorph.isOpenEmbedding

omit [TopologicalSpace (Quiver.Total C)] in
/-- The image of a subgroupoid's source fibre is its source slice in the ambient arrows. -/
theorem image_sourceFiber (S : Subgroupoid C) (x : S.objs) :
    S.hom.toPrefunctor.mapTotal '' {a : Quiver.Total S.objs | a.left = x} =
      {a : Quiver.Total C | a.left = x.val ∧ a.hom ∈ S.arrows a.left a.right} := by
  ext ⟨y, z, f⟩
  constructor
  · rintro ⟨⟨a, b, g⟩, rfl, h⟩
    cases h
    exact ⟨rfl, g.property⟩
  · rintro ⟨h, hf⟩
    dsimp only at h
    subst y
    exact ⟨⟨x, ⟨z, S.mem_objs_of_tgt hf⟩, ⟨f, hf⟩⟩, rfl, rfl⟩

/-- The subspace topologies make every subgroupoid of a topological groupoid a topological
groupoid. -/
instance isTopologicalGroupoid [TopologicalSpace C] [TauCeti.IsTopologicalGroupoid C]
    (S : Subgroupoid C) : TauCeti.IsTopologicalGroupoid S.objs :=
  S.hom.isTopologicalGroupoid_of_isInducing IsInducing.subtypeVal
    S.isEmbedding_mapTotal_hom.isInducing

end CategoryTheory.Subgroupoid
