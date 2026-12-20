/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Order.Disjointed

/-!
# `Gδ` sets under embeddings, disjointification and closed covers

Under a topological embedding `f : X → Y` whose range is a `Gδ` set in `Y`—in particular under any
open embedding—a subset `s ⊆ X` is a `Gδ` set if and only if its image `f '' s` is a `Gδ` set in
`Y`.

A set whose complement is `Gδ` is the countable union of closed sets, and disjointifying a family
of sets that are both `Gδ` and have `Gδ` complement keeps every piece's complement `Gδ`. The
disjointification is stated for any index with a locally finite order below each point, the
generality in which Mathlib defines `disjointed`.

## Main results

* `Topology.IsEmbedding.isGδ_iff_image_isGδ`: under an embedding with `Gδ` range, `s` is `Gδ` if and
  only if `f '' s` is `Gδ`.
* `Topology.IsOpenEmbedding.isGδ_iff_image_isGδ` and `Topology.IsOpenEmbedding.isGδ_image`:
  specialization to open embeddings, complementing
  `Topology.IsOpenEmbedding.isOpen_iff_image_isOpen`.
* `TauCeti.isGδ_compl_disjointed`: disjointifying a family of sets that are `Gδ` with `Gδ`
  complement leaves every piece with `Gδ` complement.
* `TauCeti.exists_isClosed_iUnion_eq_of_isGδ_compl`: a set with `Gδ` complement is a countable
  union of closed sets.
-/

public section

open Set

namespace Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- Under an embedding whose range is a `Gδ` set, a set is `Gδ` if and only if its image is `Gδ`. -/
theorem IsEmbedding.isGδ_iff_image_isGδ (hf : IsEmbedding f) (hr : IsGδ (range f)) {s : Set X} :
    IsGδ s ↔ IsGδ (f '' s) where
  mp hs := by
    obtain ⟨U, hUo, rfl⟩ := hs.eq_iInter_nat
    choose V hVo hVU using fun n => hf.isInducing.image_eq_isOpen_inter_range (hUo n)
    rw [hf.injective.injOn.image_iInter_eq]
    simp_rw [hVU]
    exact IsGδ.iInter fun n => (hVo n).isGδ.inter hr
  mpr hs := by
    simpa only [preimage_image_eq _ hf.injective] using hs.preimage hf.continuous

/-- Under an open embedding, a set is `Gδ` if and only if its image is `Gδ`. -/
theorem IsOpenEmbedding.isGδ_iff_image_isGδ (hf : IsOpenEmbedding f) {s : Set X} :
    IsGδ s ↔ IsGδ (f '' s) :=
  hf.isEmbedding.isGδ_iff_image_isGδ hf.isOpen_range.isGδ

/-- An open embedding maps `Gδ` sets to `Gδ` sets. -/
theorem IsOpenEmbedding.isGδ_image (hf : IsOpenEmbedding f) {s : Set X} (hs : IsGδ s) :
    IsGδ (f '' s) :=
  hf.isGδ_iff_image_isGδ.1 hs

end Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- Disjointifying sets that are both `Gδ` and have `Gδ` complement keeps every complement `Gδ`.
Only the finitely many indices below `i` enter the complement, so any `LocallyFiniteOrderBot`
index works. -/
theorem isGδ_compl_disjointed {ι : Type*} [Preorder ι] [LocallyFiniteOrderBot ι] {B : ι → Set X}
    (hB : ∀ i, IsGδ (B i)) (hBc : ∀ i, IsGδ (B i)ᶜ) (i : ι) : IsGδ (disjointed B i)ᶜ := by
  classical
  have heq : (disjointed B i)ᶜ = (B i)ᶜ ∪ ⋃ j ∈ Finset.Iio i, B j := by
    ext x
    simp [disjointed_eq_inter_compl]
  rw [heq]
  exact (hBc i).union (IsGδ.biUnion (Finset.Iio i).finite_toSet fun j _ ↦ hB j)

/-- A set whose complement is `Gδ` is a countable union of closed sets. -/
theorem exists_isClosed_iUnion_eq_of_isGδ_compl {F : Set X} (hF : IsGδ Fᶜ) :
    ∃ K : ℕ → Set X, (∀ i, IsClosed (K i)) ∧ ⋃ i, K i = F := by
  obtain ⟨U, hU, hFU⟩ := hF.eq_iInter_nat
  refine ⟨fun i ↦ (U i)ᶜ, fun i ↦ (hU i).isClosed_compl, ?_⟩
  rw [← compl_iInter, ← hFU, compl_compl]

end TauCeti
