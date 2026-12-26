/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Arc.Basic
public import TauCeti.Topology.FilledHull
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.RCLike.Real
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Decomposition
import TauCeti.Topology.Maps.IsOpenEmbedding
import TauCeti.Topology.Path.Basic

/-!
# Tame closed discs in a surface

A closed disc `D` in a space `X` is *tame* if it is the image of the closed unit disc under an open
embedding of the whole plane, `TauCeti.IsTameDisc D`. In a Hausdorff space its interior and frontier
are then the images of the open unit disc and of the unit circle, so that the frontier is a Jordan
curve.

By the Schoenflies theorem every Jordan curve `C` in a chart bounds a tame disc
(`TauCeti.isTameDisc_image_filledHull`). Together with the theorem on crosscuts of a Jordan domain
this shows that an arc in a tame disc `D` with only its endpoints on the frontier cuts `D` into two
tame discs (`TauCeti.IsTameDisc.exists_split`). This is the step used to subdivide a surface.

## Main definitions

* `TauCeti.IsTameDisc`: images of the closed unit disc under open embeddings of the plane.

## Main results

* `TauCeti.IsTameDisc.isJordanCurve_frontier`: the frontier of a tame disc is a Jordan curve.
* `TauCeti.isTameDisc_image_filledHull`: a Jordan curve in a chart bounds a tame disc.
* `TauCeti.IsTameDisc.exists_split`: a crosscut divides a tame disc into two tame discs.
-/

public section

open Function Metric Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {D σ : Set X} {a b : X}

/-- A **tame closed disc** in `X`: the image of the closed unit disc under an open embedding of the
plane. -/
def IsTameDisc (D : Set X) : Prop :=
  ∃ e : ℂ → X, IsOpenEmbedding e ∧ e '' closedBall 0 1 = D

/-- The definition of a tame disc, as an equivalence. -/
theorem isTameDisc_iff : IsTameDisc D ↔ ∃ e : ℂ → X, IsOpenEmbedding e ∧ e '' closedBall 0 1 = D :=
  Iff.rfl

/-- An open embedding of the plane carries the closed unit disc to a tame disc. -/
theorem _root_.Topology.IsOpenEmbedding.isTameDisc {e : ℂ → X} (he : IsOpenEmbedding e) :
    IsTameDisc (e '' closedBall 0 1) :=
  ⟨e, he, rfl⟩

/-- The interior of a tame disc is the image of the open unit disc. -/
theorem _root_.Topology.IsOpenEmbedding.interior_image_closedBall {e : ℂ → X}
    (he : IsOpenEmbedding e) : interior (e '' closedBall 0 1) = e '' ball 0 1 := by
  rw [he.interior_image, interior_closedBall _ one_ne_zero]

/-- The frontier of a tame disc in a Hausdorff space is the image of the unit circle. -/
theorem _root_.Topology.IsOpenEmbedding.frontier_image_closedBall [T2Space X] {e : ℂ → X}
    (he : IsOpenEmbedding e) : frontier (e '' closedBall 0 1) = e '' sphere 0 1 := by
  rw [he.frontier_image (isCompact_closedBall 0 1), frontier_closedBall _ one_ne_zero]

namespace IsTameDisc

/-- A tame disc is compact. -/
theorem isCompact (hD : IsTameDisc D) : IsCompact D := by
  obtain ⟨e, he, rfl⟩ := hD
  exact (isCompact_closedBall 0 1).image he.continuous

/-- A tame disc in a Hausdorff space is closed. -/
theorem isClosed [T2Space X] (hD : IsTameDisc D) : IsClosed D :=
  hD.isCompact.isClosed

/-- The interior of a tame disc is connected. -/
theorem isConnected_interior (hD : IsTameDisc D) : IsConnected (interior D) := by
  obtain ⟨e, he, rfl⟩ := hD
  rw [he.interior_image_closedBall]
  exact (isConnected_ball zero_lt_one).image e he.continuous.continuousOn

/-- A tame disc in a Hausdorff space is the closure of its interior. -/
theorem closure_interior [T2Space X] (hD : IsTameDisc D) : closure (interior D) = D := by
  refine hD.isClosed.closure_interior_subset.antisymm ?_
  obtain ⟨e, he, rfl⟩ := hD
  rw [he.interior_image_closedBall, ← closure_ball (0 : ℂ) one_ne_zero]
  exact image_closure_subset_closure_image he.continuous

/-- The frontier of a tame disc in a Hausdorff space lies in the disc. -/
theorem frontier_subset [T2Space X] (hD : IsTameDisc D) : frontier D ⊆ D :=
  hD.isClosed.frontier_subset

/-- The frontier of a tame disc in a Hausdorff space is a Jordan curve. -/
theorem isJordanCurve_frontier [T2Space X] (hD : IsTameDisc D) : IsJordanCurve (frontier D) := by
  obtain ⟨e, he, rfl⟩ := hD
  rw [he.frontier_image_closedBall]
  exact (isJordanCurve_sphere 0 one_pos).image he.continuous.continuousOn he.injective.injOn

/-- A point of a tame disc outside its frontier is an interior point. -/
theorem mem_interior_of_notMem_frontier [T2Space X] (hD : IsTameDisc D) {x : X} (hx : x ∈ D)
    (hxD : x ∉ frontier D) : x ∈ interior D := by
  by_contra h
  exact hxD (hD.isClosed.frontier_eq ▸ ⟨hx, h⟩)

end IsTameDisc

/-- **A Jordan curve in a chart bounds a tame disc**, by the Schoenflies theorem: for an open
embedding `e` of the plane and a Jordan curve `C` in the plane, `e '' filledHull C` is a tame disc
with frontier `e '' C`. -/
theorem isTameDisc_image_filledHull [T2Space X] {e : ℂ → X} (he : IsOpenEmbedding e) {C : Set ℂ}
    (hC : IsJordanCurve C) :
    IsTameDisc (e '' filledHull C) ∧ frontier (e '' filledHull C) = e '' C := by
  obtain ⟨h, hs, -, hb⟩ := hC.exists_homeomorph_image_sphere
  have he' : IsOpenEmbedding (e ∘ h) := he.comp h.isOpenEmbedding
  have hD : (e ∘ h) '' closedBall 0 1 = e '' filledHull C := by rw [image_comp, hb]
  exact ⟨⟨_, he', hD⟩, by rw [← hD, he'.frontier_image_closedBall, image_comp, hs]⟩

/-- **A crosscut divides a tame disc into two tame discs.** Let `σ` be an arc in a tame disc `D`
whose endpoints lie on the frontier of `D` and whose other points are interior to `D`. Then `D` is
the union of two tame discs that meet exactly in `σ`, and whose frontiers contain `σ` and have union
`frontier D ∪ σ`. -/
theorem IsTameDisc.exists_split [T2Space X] (hD : IsTameDisc D) (hσ : IsArcBetween a b σ)
    (ha : a ∈ frontier D) (hb : b ∈ frontier D) (hint : σ \ {a, b} ⊆ interior D) :
    ∃ D₁ D₂, IsTameDisc D₁ ∧ IsTameDisc D₂ ∧ D₁ ∪ D₂ = D ∧ D₁ ∩ D₂ = σ ∧
      frontier D₁ ∪ frontier D₂ = frontier D ∪ σ ∧ σ ⊆ frontier D₁ ∧ σ ⊆ frontier D₂ := by
  have hσD : σ ⊆ D := fun z hz ↦ by
    by_cases h : z ∈ ({a, b} : Set X)
    · rcases h with rfl | rfl
      exacts [hD.frontier_subset ha, hD.frontier_subset hb]
    · exact interior_subset (hint ⟨hz, h⟩)
  obtain ⟨e, he, rfl⟩ := hD
  rw [he.frontier_image_closedBall] at ha hb ⊢
  rw [he.interior_image_closedBall] at hint
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨b, hb, rfl⟩ := hb
  -- Read the arc in the plane, where it is a crosscut of the unit disc.
  have hσe : σ ⊆ range e := hσD.trans (image_subset_range _ _)
  obtain ⟨γ, hγ, hγσ⟩ := isArcBetween_iff.1 (hσ.preimage he.isEmbedding hσe)
  have hγσ' : e '' range γ = σ := by rw [hγσ, image_preimage_eq_of_subset hσe]
  have hγc : γ.IsCrosscut (ball 0 1) := by
    rw [Path.isCrosscut_def, frontier_ball _ one_ne_zero]
    refine ⟨hγ, ha, hb, fun t ht ↦ ?_⟩
    have ht' : γ t ∈ range γ \ {a, b} :=
      Path.image_Ioo_eq_range_sdiff_endpoints hγ ▸ mem_image_of_mem γ ht
    refine he.injective.mem_set_image.1 (hint ⟨hγσ' ▸ mem_image_of_mem e ht'.1, ?_⟩)
    rw [← image_pair, he.injective.mem_set_image]
    exact ht'.2
  obtain ⟨α, β, -, -, hu, -, hJα, hJβ, hcup, hcap⟩ :=
    hγc.exists_filledHull_union_filledHull_eq_closure isOpen_ball isBounded_ball
      (by rw [frontier_ball _ one_ne_zero]; exact isJordanCurve_sphere 0 one_pos)
  rw [frontier_ball _ one_ne_zero] at hu
  rw [closure_ball _ one_ne_zero] at hcup
  obtain ⟨h₁, h₁'⟩ := isTameDisc_image_filledHull he hJα
  obtain ⟨h₂, h₂'⟩ := isTameDisc_image_filledHull he hJβ
  refine ⟨_, _, h₁, h₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← image_union, hcup]
  · rw [← image_inter he.injective, hcap, hγσ']
  · rw [h₁', h₂', ← image_union, ← hγσ', ← image_union, ← hu, ← union_union_distrib_left,
      union_comm (range γ)]
  · exact h₁' ▸ hγσ' ▸ image_mono subset_union_left
  · exact h₂' ▸ hγσ' ▸ image_mono subset_union_left

end TauCeti
