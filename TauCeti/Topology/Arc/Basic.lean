/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Topology.CWComplex.Regular.OfCells
public import TauCeti.Topology.JordanCurve.Basic
import Mathlib.Topology.Separation.Connected
import TauCeti.Topology.Connected.Arcwise
import TauCeti.Topology.Frontier
import TauCeti.Topology.JordanCurve.Path
import TauCeti.Topology.Path.Arc
import TauCeti.Topology.Path.Basic
import TauCeti.Topology.UnitInterval.PathConnected

/-!
# Arcs as sets with two endpoints

An *arc* from `x` to `y` in a space `X` is the range of an injective path from `x` to `y`. When arcs
are cut and glued, the parametrization is irrelevant and only the set and its two endpoints matter.
This file records that notion, `TauCeti.IsArcBetween x y σ`, and the operations on it: reversal,
images and preimages, cutting at an interior point, gluing at a common endpoint, and closing up two
arcs to a Jordan curve. The proofs translate the corresponding facts about injective paths.

In a Hausdorff space, suppose two arcs meet only at their common endpoints and a preconnected
subset of their union contains both endpoints. If the subset omits a point of each arc, splitting
at those points gives two closed unions that cover the subset, one incident to each endpoint.
The unions meet only at the omitted points, contradicting preconnectedness.

## Main definitions

* `TauCeti.IsArcBetween`: `σ` is the range of an injective path from `x` to `y`.

## Main results

* `TauCeti.IsArcBetween.exists_split`: an interior point cuts an arc into two arcs that meet only
  there.
* `TauCeti.IsArcBetween.subset_or_subset_of_isPreconnected` says that in a Hausdorff space, a
  preconnected subset of the union of two arcs meeting only at their common endpoints contains
  one of the arcs if it contains both endpoints.
* `TauCeti.IsArcBetween.exists_subset_union`: the union of an arc from `x` to `y` and an arc from
  `y` to `z ≠ x` contains an arc from `x` to `z`.
* `TauCeti.IsArcBetween.inter_inter_nonempty`: in a Hausdorff space, if there is only one arc from
  `x` to `z`, it has a common point with any two arcs from `x` to `y` and from `y` to `z`.
* `TauCeti.IsArcBetween.isJordanCurve_union`: two arcs with the same endpoints and no other common
  point form a Jordan curve.
* `TauCeti.IsArcBetween.minimal_isPreconnected`: in a Hausdorff space, an arc is minimal among the
  preconnected sets that contain both its endpoints.
* `TauCeti.IsArcBetween.locallyPathConnectedSpace`: an arc that is Hausdorff as a subspace is
  locally path-connected.
* `TauCeti.IsArcBetween.isClosedCell`: an arc is a closed cell of dimension one.
* `TauCeti.IsJordanCurve.exists_isArcBetween`: two points of a Jordan curve cut it into two arcs.
* `TauCeti.IsJordanCurve.nontrivial_inter_frontier`: a Jordan curve that has points in the interior
  of a closed set and points outside it meets its frontier in at least two points.
* `TauCeti.existsUnique_isArcBetween_iff`: in a Hausdorff space without Jordan curves, two points
  are the endpoints of exactly one arc if and only if they are distinct and joined by a path.
* `TauCeti.IsJordanCurve.exists_ne_minimal_isClosed_isPreconnected`: in a Hausdorff space, these are
  two different minimal closed preconnected sets that contain both points.
-/

public section

open Function Set Topology

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {σ τ : Set X} {x y z : X}

/-- The set `σ` is an **arc** from `x` to `y`: the range of an injective path from `x` to `y`. The
endpoints are distinct, since an injective path has distinct endpoints. -/
def IsArcBetween (x y : X) (σ : Set X) : Prop :=
  ∃ γ : Path x y, Injective γ ∧ range γ = σ

/-- The definition of an arc between two points, as an equivalence. -/
theorem isArcBetween_iff : IsArcBetween x y σ ↔ ∃ γ : Path x y, Injective γ ∧ range γ = σ :=
  Iff.rfl

/-- The range of an injective path is an arc. -/
theorem isArcBetween_range {γ : Path x y} (hγ : Injective γ) : IsArcBetween x y (range γ) :=
  ⟨γ, hγ, rfl⟩

namespace IsArcBetween

/-- An arc from `x` to `y` is an arc from `y` to `x`. -/
theorem symm (h : IsArcBetween x y σ) : IsArcBetween y x σ := by
  obtain ⟨γ, hγ, rfl⟩ := h
  exact ⟨γ.symm, Path.injective_symm_iff.2 hγ, γ.symm_range⟩

/-- An arc contains its first endpoint. -/
theorem left_mem (h : IsArcBetween x y σ) : x ∈ σ := by
  obtain ⟨γ, -, rfl⟩ := h
  exact γ.source_mem_range

/-- An arc contains its second endpoint. -/
theorem right_mem (h : IsArcBetween x y σ) : y ∈ σ :=
  h.symm.left_mem

/-- An arc contains both its endpoints. -/
theorem pair_subset (h : IsArcBetween x y σ) : {x, y} ⊆ σ :=
  Set.pair_subset h.left_mem h.right_mem

/-- The endpoints of an arc are distinct. -/
theorem ne (h : IsArcBetween x y σ) : x ≠ y := by
  obtain ⟨γ, hγ, -⟩ := h
  intro hxy
  exact zero_ne_one (hγ (by rw [γ.source, γ.target, hxy]))

/-- An arc is compact. -/
theorem isCompact (h : IsArcBetween x y σ) : IsCompact σ := by
  obtain ⟨γ, -, rfl⟩ := h
  exact isCompact_range γ.continuous

/-- An arc in a Hausdorff space is closed. -/
theorem isClosed [T2Space X] (h : IsArcBetween x y σ) : IsClosed σ :=
  h.isCompact.isClosed

/-- An arc without its endpoints is connected. -/
theorem isConnected_sdiff (h : IsArcBetween x y σ) : IsConnected (σ \ {x, y}) := by
  obtain ⟨γ, hγ, rfl⟩ := h
  rw [← Path.image_Ioo_eq_range_sdiff_endpoints hγ]
  exact (isConnected_Ioo zero_lt_one).image _ γ.continuous.continuousOn

/-- In a Hausdorff space, an arc is the closure of the arc without its endpoints. -/
theorem closure_sdiff [T2Space X] (h : IsArcBetween x y σ) : closure (σ \ {x, y}) = σ := by
  obtain ⟨γ, hγ, rfl⟩ := h
  rw [← Path.image_Ioo_eq_range_sdiff_endpoints hγ, Path.closure_image_Ioo]

/-- An arc is connected. -/
theorem isConnected (h : IsArcBetween x y σ) : IsConnected σ := by
  obtain ⟨γ, -, rfl⟩ := h
  exact isConnected_range γ.continuous

/-- An arc in a T1 space has infinitely many points. -/
theorem infinite [T1Space X] (h : IsArcBetween x y σ) : σ.Infinite :=
  h.isConnected.isPreconnected.infinite_of_nontrivial ⟨x, h.left_mem, y, h.right_mem, h.ne⟩

/-- An arc that is Hausdorff as a subspace, for example any arc in a Hausdorff space, is locally
path-connected, and so locally connected. -/
theorem locallyPathConnectedSpace [T2Space σ] (h : IsArcBetween x y σ) :
    LocallyPathConnectedSpace σ := by
  obtain ⟨e, -⟩ := Path.exists_injective_path_range_eq_iff_exists_homeomorph.1
    (isArcBetween_iff.1 h)
  exact e.isOpenEmbedding.locallyPathConnectedSpace

/-- **An arc is irreducible between its endpoints**: in a Hausdorff space it is minimal among the
preconnected sets that contain both. By `Minimal.and_left` and `TauCeti.IsArcBetween.isClosed` it is
also minimal among the closed ones. -/
theorem minimal_isPreconnected [T2Space X] (h : IsArcBetween x y σ) :
    Minimal (fun k : Set X ↦ IsPreconnected k ∧ {x, y} ⊆ k) σ := by
  refine ⟨⟨h.isConnected.isPreconnected, h.pair_subset⟩, fun k ⟨hk, hxy⟩ hkσ ↦ ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := h
  obtain ⟨hx, hy⟩ := Set.pair_subset_iff.1 hxy
  have hpre := hk.preimage_of_isClosedMap hγ γ.continuous.isClosedMap hkσ
  rintro _ ⟨t, rfl⟩
  exact hpre.Icc_subset (a := 0) (b := 1) (by simpa using hx) (by simpa using hy)
    ⟨unitInterval.nonneg', unitInterval.le_one'⟩

/-- An arc is a closed cell with boundary its two endpoints, modelled on any one-dimensional real
normed space. -/
theorem isClosedCell [T2Space X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : IsArcBetween x y σ) (hE : Module.finrank ℝ E = 1) : IsClosedCell E σ {x, y} := by
  obtain ⟨γ, hγ, rfl⟩ := isArcBetween_iff.1 h
  obtain ⟨e, he⟩ := Path.exists_homeomorph_range_closedBall hγ hE
  refine isClosedCell_iff.2 ⟨fun v ↦ e.symm v, continuous_subtypeVal.comp e.symm.continuous,
    Subtype.val_injective.comp e.symm.injective, ?_, ?_⟩
  · exact (e.symm.surjective.range_comp Subtype.val).trans Subtype.range_val
  · refine Subset.antisymm ?_ fun p hp ↦ ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact (he (e.symm v)).2 (by rwa [e.apply_symm_apply])
    · have hpγ : p ∈ range γ := (isArcBetween_range hγ).pair_subset hp
      exact ⟨e ⟨p, hpγ⟩, (he ⟨p, hpγ⟩).1 hp, congrArg Subtype.val (e.symm_apply_apply ⟨p, hpγ⟩)⟩

/-- A map that is continuous and injective on an arc carries it to an arc. -/
theorem image (h : IsArcBetween x y σ) {f : X → Y} (hf : ContinuousOn f σ) (hfi : InjOn f σ) :
    IsArcBetween (f x) (f y) (f '' σ) := by
  obtain ⟨γ, hγ, rfl⟩ := h
  -- The path `γ.map' hf` is `f ∘ γ` by definition.
  exact ⟨γ.map' hf, fun s t (hst : f (γ s) = f (γ t)) ↦
    hγ (hfi (mem_range_self s) (mem_range_self t) hst), range_comp f γ⟩

/-- The preimage under an embedding of an arc in its range is an arc. -/
theorem preimage {f : X → Y} (hf : IsEmbedding f) {ρ : Set Y} (h : IsArcBetween (f x) (f y) ρ)
    (hρ : ρ ⊆ range f) : IsArcBetween x y (f ⁻¹' ρ) := by
  obtain ⟨γ, hγ, rfl⟩ := h
  choose g hg using fun t ↦ hρ (mem_range_self t)
  have hfg : f ∘ g = γ := funext hg
  refine ⟨⟨⟨g, hf.continuous_iff.2 (hfg ▸ γ.continuous)⟩, hf.injective ?_, hf.injective ?_⟩, ?_, ?_⟩
  · simpa using hg 0
  · simpa using hg 1
  · exact Injective.of_comp (f := f) (hfg ▸ hγ : Injective (f ∘ g))
  · exact (hf.injective.preimage_image (range g)).symm.trans (by rw [← range_comp, hfg])

/-- Two arcs that meet exactly at a common endpoint form an arc. -/
theorem union (hσ : IsArcBetween x y σ) (hτ : IsArcBetween y z τ) (h : σ ∩ τ = {y}) :
    IsArcBetween x z (σ ∪ τ) := by
  obtain ⟨γ, hγ, rfl⟩ := hσ
  obtain ⟨δ, hδ, rfl⟩ := hτ
  exact ⟨γ.trans δ, Path.injective_trans hγ hδ h, γ.trans_range δ⟩

/-- Two arcs with the same endpoints and no other common point form a Jordan curve. -/
theorem isJordanCurve_union [T2Space X] (hσ : IsArcBetween x y σ) (hτ : IsArcBetween x y τ)
    (h : σ ∩ τ = {x, y}) : IsJordanCurve (σ ∪ τ) := by
  obtain ⟨γ, hγ, rfl⟩ := hσ
  obtain ⟨δ, hδ, rfl⟩ := hτ
  exact isJordanCurve_range_union_range_of_inter_eq_pair hγ hδ h

/-- Two distinct points of an arc are joined by an arc inside it. -/
theorem exists_subset_of_mem (h : IsArcBetween x y σ) {p q : X} (hp : p ∈ σ) (hq : q ∈ σ)
    (hpq : p ≠ q) : ∃ τ ⊆ σ, IsArcBetween p q τ := by
  obtain ⟨γ, hγ, rfl⟩ := h
  obtain ⟨δ, hδ, hsub⟩ := Path.exists_injective_path_range_subset_of_mem_range hγ hp hq hpq
  exact ⟨range δ, hsub, isArcBetween_range hδ⟩

/-- **An interior point cuts an arc into two arcs** that meet only at that point. -/
theorem exists_split (h : IsArcBetween x y σ) (hz : z ∈ σ) (hzx : z ≠ x) (hzy : z ≠ y) :
    ∃ σ₁ σ₂, IsArcBetween x z σ₁ ∧ IsArcBetween z y σ₂ ∧ σ₁ ∪ σ₂ = σ ∧ σ₁ ∩ σ₂ = {z} := by
  obtain ⟨γ, hγ, rfl⟩ := h
  obtain ⟨t, rfl⟩ := hz
  have h0 : 0 ≠ t := fun h ↦ hzx (h ▸ γ.source)
  have h1 : t ≠ 1 := fun h ↦ hzy (h ▸ γ.target)
  have ht0 : (0 : unitInterval) ≤ t := unitInterval.nonneg'
  have ht1 : t ≤ (1 : unitInterval) := unitInterval.le_one'
  have e₁ := isArcBetween_range (Path.injective_subpath hγ h0)
  have e₂ := isArcBetween_range (Path.injective_subpath hγ h1)
  rw [Path.range_subpath, uIcc_of_le ht0, γ.source] at e₁
  rw [Path.range_subpath, uIcc_of_le ht1, γ.target] at e₂
  refine ⟨_, _, e₁, e₂, ?_, ?_⟩
  · rw [← image_union, Icc_union_Icc_eq_Icc ht0 ht1, ← unitInterval.univ_eq_Icc, image_univ]
  · rw [← image_inter hγ, Icc_inter_Icc_eq_singleton ht0 ht1, image_singleton]

/-- In a Hausdorff space, a preconnected subset of the union of two arcs meeting only at their
common endpoints contains one of the arcs if it contains both endpoints. -/
theorem subset_or_subset_of_isPreconnected {A B S : Set X} [T2Space X]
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

/-- **Arcs can be concatenated**, after cutting off a superfluous part: in a Hausdorff space the
union of an arc from `x` to `y` and an arc from `y` to `z ≠ x` contains an arc from `x` to `z`. -/
theorem exists_subset_union [T2Space X] (hσ : IsArcBetween x y σ) (hτ : IsArcBetween y z τ)
    (hxz : x ≠ z) : ∃ ρ ⊆ σ ∪ τ, IsArcBetween x z ρ := by
  by_cases hx : x ∈ τ
  · obtain ⟨ρ, hρ, h⟩ := hτ.exists_subset_of_mem hx hτ.right_mem hxz
    exact ⟨ρ, hρ.trans subset_union_right, h⟩
  obtain ⟨γ, hγ, rfl⟩ := hσ
  -- Follow the first arc until it hits the second one at `w`, and then the second one.
  obtain ⟨w, hw, δ, hδ, hsub, hmeet⟩ := Path.exists_injective_path_range_subset_inter_eq_singleton
    hγ hτ.isClosed hx ⟨y, γ.target_mem_range, hτ.left_mem⟩
  by_cases hwz : w = z
  · subst hwz
    exact ⟨_, hsub.trans subset_union_left, isArcBetween_range hδ⟩
  obtain ⟨ρ, hρ, h⟩ := hτ.exists_subset_of_mem hw hτ.right_mem hwz
  refine ⟨_, union_subset_union hsub hρ, (isArcBetween_range hδ).union h ?_⟩
  exact Subset.antisymm (hmeet ▸ inter_subset_inter_right _ hρ)
    (singleton_subset_iff.2 ⟨δ.target_mem_range, h.left_mem⟩)

/-- In a Hausdorff space let `ρ` be the only arc from `x` to `z`. Then `ρ`, an arc from `x` to `y`
and an arc from `y` to `z` have a common point. -/
theorem inter_inter_nonempty [T2Space X] {ρ : Set X} (hσ : IsArcBetween x y σ)
    (hτ : IsArcBetween y z τ) (hρ : IsArcBetween x z ρ) (h : ∃! ρ', IsArcBetween x z ρ') :
    (ρ ∩ (σ ∩ τ)).Nonempty := by
  obtain ⟨ρ', hsub, hρ'⟩ := hσ.exists_subset_union hτ hρ.ne
  obtain rfl := h.unique hρ' hρ
  exact isPreconnected_closed_iff.1 hρ.isConnected.isPreconnected σ τ hσ.isClosed hτ.isClosed hsub
    ⟨x, hρ.left_mem, hσ.left_mem⟩ ⟨z, hρ.right_mem, hτ.right_mem⟩

end IsArcBetween

/-- Two distinct points of a Jordan curve cut it into two arcs, which meet only at these points. -/
theorem IsJordanCurve.exists_isArcBetween {C : Set X} (hC : IsJordanCurve C) (hx : x ∈ C)
    (hy : y ∈ C) (hxy : x ≠ y) :
    ∃ σ τ, IsArcBetween x y σ ∧ IsArcBetween x y τ ∧ σ ∪ τ = C ∧ σ ∩ τ = {x, y} := by
  obtain ⟨α, β, hα, hβ, hu, hi⟩ :=
    hC.exists_injective_path_range_union_eq_and_inter_eq_pair hx hy hxy
  exact ⟨_, _, isArcBetween_range hα, isArcBetween_range hβ, hu, hi⟩

/-- A Jordan curve that has points in the interior of a closed set `D` and points outside `D` meets
the frontier of `D` in at least two points. -/
theorem IsJordanCurve.nontrivial_inter_frontier {J D : Set X} (hJ : IsJordanCurve J)
    (hD : IsClosed D) (h : (J ∩ interior D).Nonempty) (h' : ¬ J ⊆ D) :
    (J ∩ frontier D).Nontrivial := by
  obtain ⟨x, hx, hxD⟩ := h
  obtain ⟨y, hy, hyD⟩ := not_subset.1 h'
  obtain ⟨σ, τ, hσ, hτ, rfl, hi⟩ :=
    hJ.exists_isArcBetween hx hy fun h ↦ hyD (h ▸ interior_subset hxD)
  -- Each of the two arcs between `x` and `y` meets the frontier.
  obtain ⟨p, hp, hpD⟩ := hσ.isConnected.isPreconnected.inter_frontier_nonempty
    ⟨x, hσ.left_mem, interior_subset hxD⟩ ⟨y, hσ.right_mem, hyD⟩
  obtain ⟨q, hq, hqD⟩ := hτ.isConnected.isPreconnected.inter_frontier_nonempty
    ⟨x, hτ.left_mem, interior_subset hxD⟩ ⟨y, hτ.right_mem, hyD⟩
  refine ⟨p, ⟨Or.inl hp, hpD⟩, q, ⟨Or.inr hq, hqD⟩, ?_⟩
  rintro rfl
  rcases hi.subset ⟨hp, hq⟩ with rfl | rfl
  exacts [disjoint_left.1 disjoint_interior_frontier hxD hpD, hyD (hD.frontier_subset hpD)]

/-- **Arcs are unique where there is no Jordan curve.** In a Hausdorff space that contains no Jordan
curve, two points are the endpoints of exactly one arc if and only if they are distinct and joined
by a path. -/
theorem existsUnique_isArcBetween_iff [T2Space X] (h : ∀ C : Set X, ¬ IsJordanCurve C) :
    (∃! σ, IsArcBetween x y σ) ↔ Joined x y ∧ x ≠ y := by
  refine ⟨fun ⟨_, hσ, _⟩ ↦ ⟨?_, hσ.ne⟩, fun ⟨hj, hxy⟩ ↦ ?_⟩
  · obtain ⟨γ, -⟩ := hσ
    exact ⟨γ⟩
  · obtain ⟨γ, hγ⟩ := hj.exists_injective_path hxy
    refine ⟨range γ, isArcBetween_range hγ, ?_⟩
    rintro _ ⟨δ, hδ, rfl⟩
    exact range_eq_of_forall_not_isJordanCurve (fun C _ ↦ h C) hδ hγ

/-- **Irreducible subcontinua are not unique.** In a Hausdorff space, a Jordan curve is the union of
two different sets, each of which is minimal among the closed preconnected sets that contain two
given distinct points of the curve. They are the two arcs of
`TauCeti.IsJordanCurve.exists_isArcBetween`. -/
theorem IsJordanCurve.exists_ne_minimal_isClosed_isPreconnected [T2Space X] {C : Set X}
    (hC : IsJordanCurve C) (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    ∃ σ τ, σ ≠ τ ∧ σ ∪ τ = C ∧
      Minimal (fun k : Set X ↦ IsClosed k ∧ IsPreconnected k ∧ {x, y} ⊆ k) σ ∧
      Minimal (fun k : Set X ↦ IsClosed k ∧ IsPreconnected k ∧ {x, y} ⊆ k) τ := by
  obtain ⟨σ, τ, hσ, hτ, hu, hi⟩ := hC.exists_isArcBetween hx hy hxy
  refine ⟨σ, τ, ?_, hu, hσ.minimal_isPreconnected.and_left hσ.isClosed,
    hτ.minimal_isPreconnected.and_left hτ.isClosed⟩
  rintro rfl
  rw [inter_self] at hi
  exact hσ.infinite (hi ▸ toFinite {x, y})

end TauCeti
