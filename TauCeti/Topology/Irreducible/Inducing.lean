/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.Maps.Basic

/-!
# Irreducible sets and inducing maps

A set is irreducible exactly when its image under an inducing map is. Hence an inducing
map `f : X → Y`, for instance an embedding, identifies the irreducible components of `X` with the
maximal irreducible subsets of the range of `f`.

## Main results

* `Topology.IsInducing.isIrreducible_image_iff`: irreducibility of images under inducing maps.
* `Topology.IsInducing.bijOn_image_irreducibleComponents`: the irreducible components of the source
  of an inducing map.
* `IsIrreducible.exists_maximal_subset`: every irreducible subset of a set `S` is contained in a
  maximal one.
-/

public section

open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

namespace Topology

/-- A set is preirreducible exactly when its image under an inducing map is. -/
theorem IsInducing.isPreirreducible_image_iff (hf : IsInducing f) {s : Set X} :
    IsPreirreducible (f '' s) ↔ IsPreirreducible s := by
  refine ⟨fun h U V hU hV hsU hsV ↦ ?_, fun h ↦ h.image f hf.continuous.continuousOn⟩
  obtain ⟨U, hU, rfl⟩ := hf.isOpen_iff.1 hU
  obtain ⟨V, hV, rfl⟩ := hf.isOpen_iff.1 hV
  rw [← image_inter_nonempty_iff] at hsU hsV
  rw [← preimage_inter, ← image_inter_nonempty_iff]
  exact h U V ‹_› ‹_› hsU hsV

/-- A set is irreducible exactly when its image under an inducing map is. -/
theorem IsInducing.isIrreducible_image_iff (hf : IsInducing f) {s : Set X} :
    IsIrreducible (f '' s) ↔ IsIrreducible s :=
  and_congr image_nonempty hf.isPreirreducible_image_iff

/-- The source of an inducing map is irreducible exactly when its range is. -/
theorem IsInducing.irreducibleSpace_iff_isIrreducible_range (hf : IsInducing f) :
    IrreducibleSpace X ↔ IsIrreducible (range f) := by
  rw [irreducibleSpace_def, ← hf.isIrreducible_image_iff, top_eq_univ, image_univ]

/-- **Irreducible components and inducing maps.** Taking images under an inducing map is a bijection
from the irreducible components of the source to the maximal irreducible subsets of the range. -/
theorem IsInducing.bijOn_image_irreducibleComponents (hf : IsInducing f) :
    BijOn (f '' ·) (irreducibleComponents X)
      {T | Maximal (fun T ↦ IsIrreducible T ∧ T ⊆ range f) T} := by
  -- Irreducible components are closed, so they are inverse images.
  have hsat {s : Set X} (hs : s ∈ irreducibleComponents X) : f ⁻¹' (f '' s) = s := by
    obtain ⟨t, -, rfl⟩ := hf.isClosed_iff.1 (isClosed_of_mem_irreducibleComponents s hs)
    exact preimage_image_preimage
  have hirr {T : Set Y} (hT : IsIrreducible T ∧ T ⊆ range f) : IsIrreducible (f ⁻¹' T) :=
    hf.isIrreducible_image_iff.1 ((image_preimage_eq_of_subset hT.2).symm ▸ hT.1)
  refine ⟨fun s hs ↦ ⟨⟨hs.1.image f hf.continuous.continuousOn, image_subset_range f s⟩,
    fun T hT hsT ↦ ?_⟩, fun s hs t ht h ↦ ?_, fun T hT ↦ ⟨f ⁻¹' T, ⟨hirr hT.1, fun s hs hTs ↦ ?_⟩,
      image_preimage_eq_of_subset hT.1.2⟩⟩
  · rw [← image_preimage_eq_of_subset hT.2]
    exact image_mono (hs.2 (hirr hT) (image_subset_iff.1 hsT))
  · rw [← hsat hs, ← hsat ht]
    exact congrArg (f ⁻¹' ·) h
  · refine image_subset_iff.1 (hT.2 ⟨hs.image f hf.continuous.continuousOn,
      image_subset_range f s⟩ ?_)
    rw [← image_preimage_eq_of_subset hT.1.2]
    exact image_mono hTs

end Topology

/-- Every irreducible subset of a set `S` is contained in a maximal irreducible subset of `S`. -/
theorem IsIrreducible.exists_maximal_subset {S T : Set X} (hT : IsIrreducible T) (hTS : T ⊆ S) :
    ∃ T', T ⊆ T' ∧ Maximal (fun T ↦ IsIrreducible T ∧ T ⊆ S) T' := by
  have hS := Topology.IsInducing.subtypeVal (t := S)
  obtain ⟨t, rfl⟩ := subset_range_iff_exists_image_eq.1 (Subtype.range_coe ▸ hTS :
    T ⊆ range ((↑) : S → X))
  obtain ⟨t', ht', htt'⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible t
    (hS.isIrreducible_image_iff.1 hT)
  exact ⟨_, image_mono htt', by simpa using hS.bijOn_image_irreducibleComponents.mapsTo ht'⟩
