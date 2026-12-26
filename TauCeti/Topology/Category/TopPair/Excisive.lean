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
embedding criterion (`TopPair.isExcisive_of_isEmbedding`) and its special case for preimage
restrictions (`TopPair.isExcisive_restrictPreimagePairMap`): for `π : X → Y`, `Z : Set X`, and
`S : Set Y` such that the interiors of `π ⁻¹' S` and `Z` cover `X`, the inclusion
`TopCat.restrictPreimagePairMap π Z S : (π ⁻¹' S, π ⁻¹' S ∩ Z) ⟶ (X, Z)` is excisive.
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
    rw [closure_compl, Set.compl_subset_iff_union]
    exact hcov

/-- For `π : X → Y`, `Z : Set X`, and `S : Set Y`, if the interiors of `π ⁻¹' S` and `Z` cover
`X`, then `TopCat.restrictPreimagePairMap π Z S : (π ⁻¹' S, π ⁻¹' S ∩ Z) ⟶ (X, Z)` is
excisive. -/
lemma isExcisive_restrictPreimagePairMap {X : TopCat.{u}} {Y : Type*} (π : X → Y)
    {Z : Set X} {S : Set Y} (h : interior (π ⁻¹' S) ∪ interior Z = Set.univ) :
    IsExcisive (TopCat.restrictPreimagePairMap π Z S) := by
  refine isExcisive_of_isEmbedding _
    (by rw [TopCat.restrictPreimagePairMap_fst]; exact Topology.IsEmbedding.subtypeVal) ?_ ?_
  · rintro ⟨x, hxS⟩ hx
    rw [range_ofSubset_map, TopCat.restrictPreimagePairMap_fst_apply] at hx
    rw [range_ofInclusion_map]
    exact ⟨hxS, hx⟩
  · rw [range_ofSubset_map, TopCat.restrictPreimagePairMap_fst]
    exact (congrArg (fun s ↦ interior s ∪ interior Z) Subtype.range_coe).trans h

end TopPair
