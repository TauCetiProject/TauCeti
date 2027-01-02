/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Arc.Basic
import Mathlib.Topology.Separation.Connected
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.JordanCurve.Separation

/-!
# Points that disconnect an arc

Removing an end of an arc leaves a connected set. If the arc is Hausdorff as a subspace, for example
if it lies in a Hausdorff space, then removing any other point disconnects it. So the two ends are
determined by the arc as a set, and they are its only points that can be removed without
disconnecting it. This tells arcs apart from other curves.
A Jordan curve remains connected when any one of its points is removed, so it is not an arc, in any
topological space. Two Jordan curves in a Hausdorff space with exactly one common point form a
figure eight, which is disconnected by removing the common point and by no other point
(`TauCeti.IsJordanCurve.isConnected_union_sdiff_singleton_iff`). So it is not an arc either.

## Main results

* `TauCeti.IsArcBetween.isConnected_sdiff_singleton_iff`: removing a point of an arc that is
  Hausdorff as a subspace leaves a connected set exactly when the point is one of the two ends.
* `TauCeti.IsArcBetween.pair_eq`: an arc that is Hausdorff as a subspace determines its pair of
  ends.
* `TauCeti.IsJordanCurve.not_isArcBetween`: a Jordan curve is not an arc.
* `TauCeti.IsJordanCurve.not_isArcBetween_union`: in a Hausdorff space, a figure eight is not an
  arc.
-/

public section

open Function Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {σ C D : Set X} {x y x' y' z p : X}

namespace IsArcBetween

/-- An arc without its first end is connected. -/
theorem isConnected_sdiff_singleton_left (h : IsArcBetween x y σ) : IsConnected (σ \ {x}) := by
  obtain ⟨γ, hγ, rfl⟩ := isArcBetween_iff.1 h
  have himage : γ '' Ioc 0 1 = range γ \ {x} := by
    rw [← Icc_sdiff_left, ← unitInterval.univ_eq_Icc, image_sdiff hγ, image_univ, image_singleton,
      γ.source]
  rw [← himage]
  exact (isConnected_Ioc zero_lt_one).image _ γ.continuous.continuousOn

/-- An arc without its second end is connected. -/
theorem isConnected_sdiff_singleton_right (h : IsArcBetween x y σ) : IsConnected (σ \ {y}) :=
  h.symm.isConnected_sdiff_singleton_left

variable [T2Space σ]

/-- Removing a point other than the two ends disconnects an arc that is Hausdorff as a subspace, for
example any arc in a Hausdorff space. -/
theorem not_isPreconnected_sdiff_singleton (h : IsArcBetween x y σ) (hz : z ∈ σ) (hzx : z ≠ x)
    (hzy : z ≠ y) : ¬ IsPreconnected (σ \ {z}) := by
  -- in the subspace `σ` the point cuts the arc into two closed arcs
  have h' := h.preimage (x := (⟨x, h.left_mem⟩ : σ)) (y := ⟨y, h.right_mem⟩) .subtypeVal
    Subtype.range_val.ge
  obtain ⟨σ₁, σ₂, h₁, h₂, hunion, hinter⟩ :=
    h'.exists_split (z := ⟨z, hz⟩) hz (Subtype.coe_ne_coe.1 hzx) (Subtype.coe_ne_coe.1 hzy)
  have himage : Subtype.val '' ((σ₁ ∪ σ₂) \ {⟨z, hz⟩}) = σ \ {z} := by
    rw [hunion, image_sdiff Subtype.val_injective, Subtype.image_preimage_val, inter_self,
      image_singleton]
  rw [← himage, IsInducing.subtypeVal.isPreconnected_image]
  exact h₁.isClosed.not_isPreconnected_union_sdiff h₂.isClosed hinter.subset
    ⟨_, h₁.left_mem, (Subtype.coe_ne_coe.1 hzx).symm⟩
    ⟨_, h₂.right_mem, (Subtype.coe_ne_coe.1 hzy).symm⟩

/-- **The ends of an arc are the points that do not disconnect it.** If an arc is Hausdorff as a
subspace, then the arc without one of its points is connected exactly when the point is one of the
two ends. -/
theorem isConnected_sdiff_singleton_iff (h : IsArcBetween x y σ) (hz : z ∈ σ) :
    IsConnected (σ \ {z}) ↔ z = x ∨ z = y := by
  refine ⟨fun hconn ↦ ?_, ?_⟩
  · by_contra! hne
    exact h.not_isPreconnected_sdiff_singleton hz hne.1 hne.2 hconn.isPreconnected
  · rintro (rfl | rfl)
    exacts [h.isConnected_sdiff_singleton_left, h.isConnected_sdiff_singleton_right]

/-- An arc that is Hausdorff as a subspace has exactly two points that can be removed without
disconnecting it, its two ends. -/
theorem setOf_isConnected_sdiff_singleton (h : IsArcBetween x y σ) :
    {z ∈ σ | IsConnected (σ \ {z})} = {x, y} := by
  ext z
  rw [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun hz ↦ (h.isConnected_sdiff_singleton_iff hz.1).1 hz.2, fun hz ↦ ?_⟩
  have hzσ : z ∈ σ := h.pair_subset hz
  exact ⟨hzσ, (h.isConnected_sdiff_singleton_iff hzσ).2 hz⟩

/-- An arc that is Hausdorff as a subspace determines its pair of ends. -/
theorem pair_eq (h : IsArcBetween x y σ) (h' : IsArcBetween x' y' σ) :
    ({x, y} : Set X) = {x', y'} :=
  h.setOf_isConnected_sdiff_singleton.symm.trans h'.setOf_isConnected_sdiff_singleton

end IsArcBetween

namespace IsJordanCurve

/-- A Jordan curve is not an arc: no point disconnects it. The space need not be Hausdorff, since
the curve is. -/
theorem not_isArcBetween (hC : IsJordanCurve C) : ¬ IsArcBetween x y C := fun h ↦ by
  obtain ⟨e⟩ := isJordanCurve_iff.1 hC
  have : T2Space C := e.symm.t2Space
  obtain ⟨z, hz, hzxy⟩ := h.isConnected_sdiff.nonempty
  exact hzxy ((h.isConnected_sdiff_singleton_iff hz).1
    (hC.isPathConnected_sdiff_singleton z).isConnected)

variable [T2Space X]

/-- **A figure eight is not an arc.** Two Jordan curves in a Hausdorff space with exactly one common
point do not form an arc: all their other points can be removed without disconnecting the union,
and there are more than two of them. -/
theorem not_isArcBetween_union (hC : IsJordanCurve C) (hD : IsJordanCurve D) (h : C ∩ D = {p}) :
    ¬ IsArcBetween x y (C ∪ D) := fun hσ ↦ by
  have hsub : C ⊆ {p, x, y} := fun z hz ↦ by
    by_cases hzp : z = p
    · exact Or.inl hzp
    · exact Or.inr ((hσ.isConnected_sdiff_singleton_iff (Or.inl hz)).1
        ((hC.isConnected_union_sdiff_singleton_iff hD h).2 hzp))
  exact hC.isConnected.isPreconnected.infinite_of_nontrivial
    (not_subsingleton_iff.1 hC.not_subsingleton) ((toFinite _).subset hsub)

end IsJordanCurve

end TauCeti
