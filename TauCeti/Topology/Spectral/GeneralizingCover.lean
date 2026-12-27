/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Spectral.ProConstructible

/-!
# Directed covers by pro-constructible generalizing subsets

For any subset of a topological space, its pro-constructible generalizing subsets
are directed under inclusion (`TauCeti.directedOn_isProConstructible_stableUnderGeneralization`).
If the space is prespectral and the subset is generalizing, each point lies in such a stage
(`StableUnderGeneralization.exists_isProConstructible_mem`). Hence the stages cover the subset
(`StableUnderGeneralization.sUnion_isProConstructible`).

Here inclusion means inclusion of sets of points. In Scholze, *Étale cohomology of diamonds*,
§10, Proposition 10.5, the stages must lie in the given sub-v-sheaf as subsheaves.
This condition can select a smaller family.
-/

public section

namespace TauCeti

open Set

variable {X : Type*} [TopologicalSpace X] {s : Set X}

/-- The pro-constructible generalizing subsets of a given set are directed by inclusion. -/
theorem directedOn_isProConstructible_stableUnderGeneralization (s : Set X) :
    DirectedOn (· ⊆ ·) {t | t ⊆ s ∧ IsProConstructible t ∧ StableUnderGeneralization t} :=
  directedOn_of_sup_mem fun _ _ ht hu ↦
    ⟨union_subset ht.1 hu.1, ht.2.1.union hu.2.1, fun _ _ h ↦ Or.imp (ht.2.2 h) (hu.2.2 h)⟩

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
