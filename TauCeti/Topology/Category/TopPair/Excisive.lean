/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.TopPair

/-!
# Excisive maps from embeddings and excisive triads

A morphism `g : (V, C) ⟶ (X, B)` in `TopPair` is excisive (`TopPair.IsExcisive`) when it is an
embedding, `g(C) = g(V) ∩ B`, and `closure (g(V)ᶜ) ⊆ interior B`. This file supplies the
embedding criterion (`TopPair.isExcisive_of_isEmbedding`) and its main instance: for subsets `U`
and `V` of a space `X` whose interiors cover `X`, the inclusion `(U, U ∩ V) ⟶ (X, V)`
(`TopPair.interInclusion`) is excisive (`TopPair.isExcisive_interInclusion`).
-/

public section

open CategoryTheory

universe u

namespace TopPair

/-- A map of topological pairs `g : (V, C) ⟶ (X, B)` is excisive when its ambient component is an
embedding, `C` is the full preimage of `B`, and the interiors of `g(V)` and `B` cover `X`. -/
lemma isExcisive_of_isEmbedding {V X : TopPair.{u}} (g : V ⟶ X)
    (hf : Topology.IsEmbedding (Hom.fst g))
    (hsnd : ∀ x, Hom.fst g x ∈ Set.range X.map → x ∈ Set.range V.map)
    (hcov : interior (Set.range (Hom.fst g)) ∪ interior (Set.range X.map) = Set.univ) :
    IsExcisive g where
  isEmbedding_fst := hf
  range_fst_map := by
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨⟨V.map v, rfl⟩, ⟨Hom.snd g v, Hom.w_apply g v⟩⟩
    · rintro ⟨⟨x, rfl⟩, hy⟩
      obtain ⟨v, rfl⟩ := hsnd x hy
      exact ⟨v, rfl⟩
  closure_range_fst_compl := by
    refine (closure_minimal (Set.compl_subset_compl.2 interior_subset)
      isOpen_interior.isClosed_compl).trans ?_
    intro y hy
    have hmem : y ∈ interior (Set.range (Hom.fst g)) ∪ interior (Set.range X.map) :=
      hcov.symm ▸ Set.mem_univ y
    exact hmem.resolve_left hy

/-- The inclusion of pairs `(U, U ∩ V) ⟶ (X, V)` for subsets `U` and `V` of `X`. -/
def interInclusion {X : TopCat.{u}} (U V : Set X) :
    ofInclusion (X := X) (Set.inter_subset_left : U ∩ V ⊆ U) ⟶ ofSubset V :=
  ofHom (TopCat.ofHom (ContinuousMap.subtypeVal U))
    (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)) rfl

@[simp]
lemma interInclusion_fst {X : TopCat.{u}} (U V : Set X) :
    Hom.fst (interInclusion U V) = TopCat.ofHom (ContinuousMap.subtypeVal U) :=
  (rfl)

@[simp]
lemma interInclusion_snd {X : TopCat.{u}} (U V : Set X) :
    Hom.snd (interInclusion U V) =
      TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right) :=
  (rfl)

/-- For subsets `U` and `V` of `X` whose interiors cover `X`, the inclusion
`(U, U ∩ V) ⟶ (X, V)` is excisive. -/
lemma isExcisive_interInclusion {X : TopCat.{u}} {U V : Set X}
    (hUV : interior U ∪ interior V = Set.univ) :
    IsExcisive (interInclusion U V) := by
  refine isExcisive_of_isEmbedding (interInclusion U V) Topology.IsEmbedding.subtypeVal ?_ ?_
  · rintro ⟨x, hxU⟩ hx
    rw [range_ofSubset_map] at hx
    rw [range_ofInclusion_map]
    exact ⟨hxU, hx⟩
  · rw [range_ofSubset_map, interInclusion_fst]
    exact (congrArg (fun s ↦ interior s ∪ interior V) Subtype.range_coe).trans hUV

end TopPair
