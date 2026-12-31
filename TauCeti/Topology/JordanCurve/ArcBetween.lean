/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Arc.Basic

/-!
# The arc between two points of a punctured Jordan curve

The arc between two points of a Jordan curve that avoids a third point is the least
preconnected subset of the punctured curve containing the two endpoints. The homeomorphism
with the circle makes the curve a Hausdorff subspace.

In a Hausdorff space, if a preconnected set containing the common endpoints of two arcs
omits a point of each arc, split the arcs at those points. The pieces incident to each endpoint
form a closed set. If the two arcs meet only at the endpoints, the closed sets can meet only
at the omitted points, so they cannot both meet the preconnected set.

## Main results

* `TauCeti.IsArcBetween.subset_or_subset_of_isPreconnected` shows that a preconnected subset of
  two arcs meeting exactly at their endpoints contains one of the arcs if it contains both
  endpoints.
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

variable {X : Type*} [TopologicalSpace X] {x y z : X} {A B C S : Set X}

/-- A preconnected subset of the union of two arcs meeting only at their common endpoints contains
one of the arcs if it contains both endpoints. -/
theorem IsArcBetween.subset_or_subset_of_isPreconnected [T2Space X]
    (hA : IsArcBetween x y A) (hB : IsArcBetween x y B) (hAB : A ∩ B ⊆ {x, y})
    (hpre : IsPreconnected S) (hS : S ⊆ A ∪ B) (hxyS : {x, y} ⊆ S) : A ⊆ S ∨ B ⊆ S := by
  by_contra h
  obtain ⟨hAS, hBS⟩ := not_or.mp h
  obtain ⟨a, haA, haS⟩ := not_subset.mp hAS
  obtain ⟨b, hbB, hbS⟩ := not_subset.mp hBS
  obtain ⟨hx, hy⟩ := pair_subset_iff.mp hxyS
  obtain ⟨A₁, A₂, hA₁, hA₂, hAu, hAi⟩ := hA.exists_split haA
    (fun h ↦ haS (h.symm ▸ hx)) (fun h ↦ haS (h.symm ▸ hy))
  obtain ⟨B₁, B₂, hB₁, hB₂, hBu, hBi⟩ := hB.exists_split hbB
    (fun h ↦ hbS (h.symm ▸ hx)) (fun h ↦ hbS (h.symm ▸ hy))
  obtain ⟨hA₁A, hA₂A⟩ := union_subset_iff.mp hAu.subset
  obtain ⟨hB₁B, hB₂B⟩ := union_subset_iff.mp hBu.subset
  have hcover : S ⊆ (A₁ ∪ B₁) ∪ (A₂ ∪ B₂) := by
    rwa [union_union_union_comm, hAu, hBu]
  -- Preconnectedness forces the two closed sets incident to the endpoints to meet in S.
  obtain ⟨p, hpS, hp₁, hp₂⟩ := isPreconnected_closed_iff.mp hpre _ _
    (hA₁.isClosed.union hB₁.isClosed) (hA₂.isClosed.union hB₂.isClosed) hcover
    ⟨x, hx, mem_union_left _ hA₁.left_mem⟩ ⟨y, hy, mem_union_left _ hA₂.right_mem⟩
  rcases hp₁ with hpA₁ | hpB₁ <;> rcases hp₂ with hpA₂ | hpB₂
  · exact haS (mem_singleton_iff.mp (hAi.subset ⟨hpA₁, hpA₂⟩) ▸ hpS)
  · rcases hAB ⟨hA₁A hpA₁, hB₂B hpB₂⟩ with rfl | rfl
    · exact hB₁.ne (mem_singleton_iff.mp (hBi.subset ⟨hB₁.left_mem, hpB₂⟩))
    · exact hA₂.ne.symm (mem_singleton_iff.mp (hAi.subset ⟨hpA₁, hA₂.right_mem⟩))
  · rcases hAB ⟨hA₂A hpA₂, hB₁B hpB₁⟩ with rfl | rfl
    · exact hA₁.ne (mem_singleton_iff.mp (hAi.subset ⟨hA₁.left_mem, hpA₂⟩))
    · exact hB₂.ne.symm (mem_singleton_iff.mp (hBi.subset ⟨hpB₁, hB₂.right_mem⟩))
  · exact hbS (mem_singleton_iff.mp (hBi.subset ⟨hpB₁, hpB₂⟩) ▸ hpS)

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
  obtain ⟨e⟩ := isJordanCurve_iff.mp hC
  have : T2Space C := e.symm.t2Space
  let i : C → X := Subtype.val
  let xC : C := ⟨x, hx⟩
  let yC : C := ⟨y, hy⟩
  have hRange : A ∪ B = range i := hUnion.trans Subtype.range_val.symm
  obtain ⟨hArange, hBrange⟩ := union_subset_iff.mp hRange.subset
  have hA' : IsArcBetween xC yC (i ⁻¹' A) :=
    IsArcBetween.preimage IsEmbedding.subtypeVal hA hArange
  have hB' : IsArcBetween xC yC (i ⁻¹' B) :=
    IsArcBetween.preimage IsEmbedding.subtypeVal hB hBrange
  have hEndpoints : i ⁻¹' {x, y} = {xC, yC} := by
    simpa only [image_pair] using Subtype.val_injective.preimage_image ({xC, yC} : Set C)
  have hInter' : i ⁻¹' A ∩ i ⁻¹' B = {xC, yC} := by
    rw [← preimage_inter, hInter, hEndpoints]
  rintro S ⟨hSC, hpre, hxyS⟩
  have hS : S ⊆ A ∪ B := hUnion.symm ▸ hSC.trans sdiff_subset
  have hpre' : IsPreconnected (i ⁻¹' S) := by
    rwa [← IsInducing.subtypeVal.isPreconnected_image,
      image_preimage_eq_of_subset (hS.trans hRange.subset)]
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
  obtain ⟨e⟩ := isJordanCurve_iff.mp hC
  have : T2Space C := e.symm.t2Space
  let i : C → X := Subtype.val
  let xC : C := ⟨x, hx⟩
  let yC : C := ⟨y, hy⟩
  have hArange : A ⊆ range i := Subtype.range_val.symm ▸ hleast.1.1.trans sdiff_subset
  have hBrange : B ⊆ range i := Subtype.range_val.symm ▸ hBC.trans sdiff_subset
  have hA' : IsArcBetween xC yC (i ⁻¹' A) :=
    IsArcBetween.preimage IsEmbedding.subtypeVal hA hArange
  have hB' : IsArcBetween xC yC (i ⁻¹' B) :=
    IsArcBetween.preimage IsEmbedding.subtypeVal hB hBrange
  refine (preimage_eq_preimage' hBrange hArange).mp ?_
  exact hB'.minimal_isPreconnected.eq_of_superset hA'.minimal_isPreconnected.prop
    (preimage_mono (hleast.2 ⟨hBC, hB.isConnected.isPreconnected, hB.pair_subset⟩))

end TauCeti
