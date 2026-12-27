/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Spectral.ProConstructible

/-!
# Directed covers by pro-constructible generalizing subsets

In a prespectral space, a generalizing subset is the union of the pro-constructible
generalizing subsets it contains. `TauCeti.directedOn_isProConstructible` gives
directedness under inclusion and `StableUnderGeneralization.sUnion_isProConstructible`
gives the cover. This is the topological step in Scholze, *Étale cohomology of diamonds*,
§10, Proposition 10.5.
-/

public section

namespace TauCeti

open Set

variable {X : Type*} [TopologicalSpace X] {s : Set X}

/-- A finite family of pro-constructible generalizing subsets of `s` has a common
upper bound of the same kind, namely its union. -/
theorem exists_isProConstructible_upperBound {F : Set (Set X)} (hF : F.Finite)
    (h : ∀ t ∈ F, t ⊆ s ∧ IsProConstructible t ∧ StableUnderGeneralization t) :
    ∃ u ⊆ s, IsProConstructible u ∧ StableUnderGeneralization u ∧ ∀ t ∈ F, t ⊆ u := by
  refine ⟨⋃₀ F, sUnion_subset (fun t ht ↦ (h t ht).1), ?_,
    stableUnderGeneralization_sUnion F (fun t ht ↦ (h t ht).2.2),
    fun _ ht ↦ subset_sUnion_of_mem ht⟩
  rw [sUnion_eq_biUnion]
  exact hF.isProConstructible_biUnion (fun t ht ↦ (h t ht).2.1)

/-- The pro-constructible generalizing subsets of a given set are directed by inclusion. -/
theorem directedOn_isProConstructible (s : Set X) :
    DirectedOn (· ⊆ ·) {t | t ⊆ s ∧ IsProConstructible t ∧ StableUnderGeneralization t} := by
  intro t ht u hu
  obtain ⟨v, hv, hp, hg, hle⟩ := exists_isProConstructible_upperBound
    (F := {t, u}) ((finite_singleton u).insert t) (s := s) (by
      intro w hw
      simp only [mem_insert_iff, mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact ht
      · exact hu)
  exact ⟨v, ⟨hv, hp, hg⟩, hle t (by simp), hle u (by simp)⟩

/-- Each point of a generalizing subset of a prespectral space belongs to a
pro-constructible generalizing subset contained in it. -/
theorem _root_.StableUnderGeneralization.exists_isProConstructible_mem [PrespectralSpace X]
    (hs : StableUnderGeneralization s) {x : X} (hx : x ∈ s) :
    ∃ t ⊆ s, IsProConstructible t ∧ StableUnderGeneralization t ∧ x ∈ t :=
  ⟨{y | y ⤳ x}, fun _ hy ↦ hs hy hx, isProConstructible_setOfPred_specializes x,
    fun _ _ hab hb ↦ hab.trans hb, specializes_refl x⟩

/-- A generalizing subset of a prespectral space is covered by its pro-constructible
generalizing subsets. -/
theorem _root_.StableUnderGeneralization.sUnion_isProConstructible [PrespectralSpace X]
    (hs : StableUnderGeneralization s) :
    ⋃₀ {t | t ⊆ s ∧ IsProConstructible t ∧ StableUnderGeneralization t} = s := by
  refine Subset.antisymm (sUnion_subset fun _ ht ↦ ht.1) ?_
  intro x hx
  obtain ⟨t, hts, hp, hg, hxt⟩ := hs.exists_isProConstructible_mem hx
  exact mem_sUnion.mpr ⟨t, ⟨hts, hp, hg⟩, hxt⟩

end TauCeti
