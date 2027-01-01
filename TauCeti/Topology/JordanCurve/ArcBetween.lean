/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Arc.Basic

/-!
# The arc between two points of a punctured Jordan curve

For a Jordan curve in any topological space, the arc between two points that avoids a third point
is the least preconnected subset of the punctured curve containing both endpoints. The
homeomorphism with the circle makes the curve a Hausdorff subspace. Splitting the curve at the two
endpoints gives a union of two arcs, so `TauCeti.IsArcBetween.subset_or_subset_of_isPreconnected`
applies to each preconnected subset of the punctured curve that contains both endpoints.

## Main results

* `TauCeti.IsJordanCurve.exists_isArcBetween_isLeast_sdiff_singleton` identifies the least
  preconnected subset of a punctured Jordan curve containing the given endpoints as an arc.
* `TauCeti.IsJordanCurve.existsUnique_isArcBetween_sdiff_singleton` gives uniqueness as a set.

## Source

The choice of a boundary arc avoiding a marked point is motivated by Wu Xiaobin's
[Schwarz domains formalization](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/Ch05/S20_SchwarzDomains.lean#L9007-L9109),
copyright 2026 Wu Xiaobin, distributed under the
[Apache License 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/LICENSE).
The example `LiZhongQC.s20g_bt_arc_component` separates arcs in circle coordinates. The proof
here uses closed pieces of abstract arcs.
-/

public section

open Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {x y z : X} {A B C : Set X}

private theorem IsJordanCurve.preimage_arcs (hC : IsJordanCurve C) (hx : x ∈ C) (hy : y ∈ C)
    (hA : IsArcBetween x y A) (hB : IsArcBetween x y B) (hAB : A ∪ B ⊆ C) :
    T2Space C ∧ A ⊆ range (Subtype.val : C → X) ∧ B ⊆ range (Subtype.val : C → X) ∧
      IsArcBetween (⟨x, hx⟩ : C) ⟨y, hy⟩ (Subtype.val ⁻¹' A) ∧
      IsArcBetween (⟨x, hx⟩ : C) ⟨y, hy⟩ (Subtype.val ⁻¹' B) := by
  obtain ⟨e⟩ := isJordanCurve_iff.mp hC
  have hRange : A ∪ B ⊆ range (Subtype.val : C → X) := by
    simpa only [Subtype.range_val] using hAB
  obtain ⟨hArange, hBrange⟩ := union_subset_iff.mp hRange
  exact ⟨e.symm.t2Space, hArange, hBrange, hA.preimage IsEmbedding.subtypeVal hArange,
    hB.preimage IsEmbedding.subtypeVal hBrange⟩

/-- For three distinct points `x`, `y`, and `z` on a Jordan curve `C`, the least preconnected
subset of `C \ {z}` containing `x` and `y` is an arc from `x` to `y`. -/
theorem IsJordanCurve.exists_isArcBetween_isLeast_sdiff_singleton (hC : IsJordanCurve C)
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    ∃ A, IsArcBetween x y A ∧
      IsLeast {S : Set X | S ⊆ C \ {z} ∧ IsPreconnected S ∧ {x, y} ⊆ S} A := by
  obtain ⟨A, B, hA, hB, hUnion, hInter, hzB⟩ :
      ∃ A B, IsArcBetween x y A ∧ IsArcBetween x y B ∧
        A ∪ B = C ∧ A ∩ B = {x, y} ∧ z ∈ B := by
    obtain ⟨A, B, hA, hB, hUnion, hInter⟩ := hC.exists_isArcBetween hx hy hxy
    rcases (show z ∈ A ∪ B from hUnion.symm ▸ hz) with hzA | hzB
    · exact ⟨B, A, hB, hA, (union_comm B A).trans hUnion, (inter_comm B A).trans hInter, hzA⟩
    · exact ⟨A, B, hA, hB, hUnion, hInter, hzB⟩
  have hzxy : z ∉ ({x, y} : Set X) := by simp [hzx, hzy]
  have hzA : z ∉ A := fun hzA ↦ hzxy (hInter.subset ⟨hzA, hzB⟩)
  refine ⟨A, hA, ⟨⟨subset_sdiff_singleton (hUnion ▸ subset_union_left) hzA,
    hA.isConnected.isPreconnected, hA.pair_subset⟩, ?_⟩⟩
  obtain ⟨hT2, hArange, hBrange, hA', hB'⟩ := hC.preimage_arcs hx hy hA hB hUnion.subset
  let i : C → X := Subtype.val
  let xC : C := ⟨x, hx⟩
  let yC : C := ⟨y, hy⟩
  have hEndpoints : i ⁻¹' {x, y} = {xC, yC} := by
    simpa only [image_pair] using Subtype.val_injective.preimage_image ({xC, yC} : Set C)
  have hInter' : i ⁻¹' A ∩ i ⁻¹' B = {xC, yC} := by
    rw [← preimage_inter, hInter, hEndpoints]
  rintro S ⟨hSC, hpre, hxyS⟩
  have hS : S ⊆ A ∪ B := hUnion.symm ▸ hSC.trans sdiff_subset
  have hpre' : IsPreconnected (i ⁻¹' S) := by
    rwa [← IsInducing.subtypeVal.isPreconnected_image,
      image_preimage_eq_of_subset (hS.trans (union_subset hArange hBrange))]
  have hS' : i ⁻¹' S ⊆ i ⁻¹' A ∪ i ⁻¹' B := by
    simpa only [preimage_union] using preimage_mono (f := i) hS
  refine (preimage_subset_preimage_iff hArange).mp ?_
  exact (hA'.subset_or_subset_of_isPreconnected hB' hInter'.subset hpre' hS'
    (hEndpoints ▸ preimage_mono hxyS)).resolve_right
    fun hBS ↦ (hSC ((preimage_subset_preimage_iff hBrange).mp hBS hzB)).2 rfl

/-- For three distinct points `x`, `y`, and `z` on a Jordan curve `C`, there is a unique arc image
from `x` to `y` contained in `C \ {z}`. -/
theorem IsJordanCurve.existsUnique_isArcBetween_sdiff_singleton (hC : IsJordanCurve C)
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    ∃! A, IsArcBetween x y A ∧ A ⊆ C \ {z} := by
  obtain ⟨A, hA, hleast⟩ := hC.exists_isArcBetween_isLeast_sdiff_singleton hx hy hz hxy hzx hzy
  refine ⟨A, ⟨hA, hleast.1.1⟩, ?_⟩
  rintro B ⟨hB, hBC⟩
  obtain ⟨hT2, hArange, hBrange, hA', hB'⟩ := hC.preimage_arcs hx hy hA hB
    (union_subset (hleast.1.1.trans sdiff_subset) (hBC.trans sdiff_subset))
  refine (preimage_eq_preimage' hBrange hArange).mp ?_
  exact hB'.minimal_isPreconnected.eq_of_superset hA'.minimal_isPreconnected.prop
    (preimage_mono (hleast.2 ⟨hBC, hB.isConnected.isPreconnected, hB.pair_subset⟩))

end TauCeti
