/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocalAtTarget

/-!
# Properness is local on the target

A continuous map is proper if and only if its restrictions over an open cover of the target
are proper. This allows properness of maps into spaces assembled from open pieces to be checked
piecewise. The cover need not be finite, and neither space needs a separation axiom.

We use Mathlib's characterization of proper maps as continuous closed maps with compact fibres.
Closedness is already local on the target; each fibre is homeomorphic to the corresponding
fibre of a restriction. In particular, this argument does not require local compactness or a
compactly generated target, as a characterization using compact preimages alone would.

A map which is proper only over a subset `s` of the target still has compact preimages of the
compact subsets of `s` (`IsProperMap.isCompact_preimage_of_restrictPreimage`), and in particular
compact fibres over the points of `s`.

The continuity hypothesis is essential: continuity of restrictions over an open cover of the
*target* does not, by itself, imply continuity of the original map.

## References

* N. Bourbaki, *General Topology*, Chapter I, §10 (proper mappings).
-/

public section

open Set Topology TopologicalSpace

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {f : X → Y} {U : ι → Opens Y}

/-- If `f` is proper over a subset `s` of its target, then the preimage under `f` of a compact
subset of `s` is compact. -/
theorem IsProperMap.isCompact_preimage_of_restrictPreimage {s : Set Y}
    (hf : IsProperMap (s.restrictPreimage f)) {K : Set Y} (hK : IsCompact K) (hKs : K ⊆ s) :
    IsCompact (f ⁻¹' K) := by
  have h := hf.isCompact_preimage
    (IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK (by rwa [Subtype.range_coe]))
  rwa [IsEmbedding.subtypeVal.isCompact_iff, image_val_preimage_restrictPreimage,
    Subtype.image_preimage_coe, inter_eq_right.2 hKs] at h

/-- If `f` is proper over a subset `s` of its target, then a space mapped by an inducing map onto
the fibre of `f` over a point of `s` is compact. -/
theorem IsProperMap.compactSpace_of_isInducing_of_restrictPreimage {Z : Type*} [TopologicalSpace Z]
    {s : Set Y} (hf : IsProperMap (s.restrictPreimage f)) {i : Z → X} (hi : IsInducing i) {y : Y}
    (hy : y ∈ s) (hiy : range i = f ⁻¹' {y}) : CompactSpace Z := by
  rw [← isCompact_univ_iff, hi.isCompact_iff, image_univ, hiy]
  exact hf.isCompact_preimage_of_restrictPreimage isCompact_singleton (singleton_subset_iff.2 hy)

/-- Properness of a continuous map can be checked over any open cover of its target.
No finiteness or separation hypothesis is needed. -/
theorem TopologicalSpace.IsOpenCover.isProperMap_iff_restrictPreimage
    (hU : IsOpenCover U) (hf : Continuous f) :
    IsProperMap f ↔ ∀ i, IsProperMap ((U i : Set Y).restrictPreimage f) := by
  refine ⟨fun h i ↦ h.restrictPreimage _, fun h ↦ ?_⟩
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨hf, hU.isClosedMap_iff_restrictPreimage.2 (fun i ↦ (h i).isClosedMap), fun y ↦ ?_⟩
  obtain ⟨i, hy⟩ := hU.exists_mem y
  exact (h i).isCompact_preimage_of_restrictPreimage isCompact_singleton (singleton_subset_iff.2 hy)

/-- A continuous map is proper if, around each target point, its restriction over some open
neighbourhood is proper. The neighbourhoods need not form a locally finite family. -/
theorem Continuous.isProperMap_of_locally (hf : Continuous f)
    (h : ∀ y : Y, ∃ V : Opens Y, y ∈ V ∧ IsProperMap ((V : Set Y).restrictPreimage f)) :
    IsProperMap f := by
  choose V hy hV using h
  have hcover : IsOpenCover V := IsOpenCover.of_sets (fun y ↦ (V y).isOpen)
    (iUnion_eq_univ_iff.2 fun y ↦ ⟨y, hy y⟩)
  exact (hcover.isProperMap_iff_restrictPreimage hf).2 hV
