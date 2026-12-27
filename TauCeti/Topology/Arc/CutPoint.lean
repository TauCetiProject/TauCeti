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
import TauCeti.Topology.Path.Basic

/-!
# Points that disconnect an arc

Removing an end of an arc leaves a connected set, and in a Hausdorff space removing any other point
of the arc disconnects it. So the two ends are determined by the arc as a set, and they are its only
points that can be removed without disconnecting it. This tells arcs apart from other curves.
A Jordan curve remains connected when any one of its points is removed. Two Jordan curves with
exactly one common point form a figure eight, which is disconnected by removing the common point and
by no other point. Neither of them is an arc.

## Main results

* `TauCeti.IsArcBetween.isConnected_sdiff_singleton_iff`: removing a point of an arc leaves a
  connected set exactly when the point is one of the two ends.
* `TauCeti.IsArcBetween.pair_eq`: an arc determines its pair of ends.
* `TauCeti.IsJordanCurve.not_isArcBetween`: a Jordan curve is not an arc.
* `TauCeti.IsJordanCurve.isConnected_union_sdiff_singleton_iff`: removing a point from a figure
  eight leaves a connected set exactly when the point is not the double point.
* `TauCeti.IsJordanCurve.not_isArcBetween_union`: a figure eight is not an arc.
-/

public section

open Function Set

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

variable [T2Space X]

/-- Removing a point other than the two ends disconnects an arc in a Hausdorff space. -/
theorem not_isPreconnected_sdiff_singleton (h : IsArcBetween x y σ) (hz : z ∈ σ) (hzx : z ≠ x)
    (hzy : z ≠ y) : ¬ IsPreconnected (σ \ {z}) := by
  obtain ⟨σ₁, σ₂, h₁, h₂, rfl, hinter⟩ := h.exists_split hz hzx hzy
  exact h₁.isClosed.not_isPreconnected_union_sdiff h₂.isClosed hinter.subset
    ⟨x, h₁.left_mem, hzx.symm⟩ ⟨y, h₂.right_mem, hzy.symm⟩

/-- **The ends of an arc are the points that do not disconnect it.** In a Hausdorff space, an arc
without one of its points is connected exactly when the point is one of the two ends. -/
theorem isConnected_sdiff_singleton_iff (h : IsArcBetween x y σ) (hz : z ∈ σ) :
    IsConnected (σ \ {z}) ↔ z = x ∨ z = y := by
  refine ⟨fun hconn ↦ ?_, ?_⟩
  · by_contra! hne
    exact h.not_isPreconnected_sdiff_singleton hz hne.1 hne.2 hconn.isPreconnected
  · rintro (rfl | rfl)
    exacts [h.isConnected_sdiff_singleton_left, h.isConnected_sdiff_singleton_right]

/-- An arc in a Hausdorff space has exactly two points that can be removed without disconnecting it,
its two ends. -/
theorem setOf_isConnected_sdiff_singleton (h : IsArcBetween x y σ) :
    {z ∈ σ | IsConnected (σ \ {z})} = {x, y} := by
  ext z
  rw [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun hz ↦ (h.isConnected_sdiff_singleton_iff hz.1).1 hz.2, fun hz ↦ ?_⟩
  have hzσ : z ∈ σ := h.pair_subset hz
  exact ⟨hzσ, (h.isConnected_sdiff_singleton_iff hzσ).2 hz⟩

/-- An arc in a Hausdorff space determines its pair of ends. -/
theorem pair_eq (h : IsArcBetween x y σ) (h' : IsArcBetween x' y' σ) :
    ({x, y} : Set X) = {x', y'} :=
  h.setOf_isConnected_sdiff_singleton.symm.trans h'.setOf_isConnected_sdiff_singleton

end IsArcBetween

namespace IsJordanCurve

variable [T2Space X]

/-- A Jordan curve in a Hausdorff space is not an arc: no point disconnects it. -/
theorem not_isArcBetween (hC : IsJordanCurve C) : ¬ IsArcBetween x y C := fun h ↦ by
  obtain ⟨z, hz, hzxy⟩ := h.isConnected_sdiff.nonempty
  exact hzxy ((h.isConnected_sdiff_singleton_iff hz).1
    (hC.isPathConnected_sdiff_singleton z).isConnected)

/-- **The double point is the only point that disconnects a figure eight.** If two Jordan curves in
a Hausdorff space have exactly one common point `p`, their union without a point `z` is connected
exactly when `z ≠ p`. -/
theorem isConnected_union_sdiff_singleton_iff (hC : IsJordanCurve C) (hD : IsJordanCurve D)
    (h : C ∩ D = {p}) : IsConnected ((C ∪ D) \ {z}) ↔ z ≠ p := by
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro hconn rfl
    exact hC.isClosed.not_isPreconnected_union_sdiff hD.isClosed h.subset
      (hC.isPathConnected_sdiff_singleton z).nonempty
      (hD.isPathConnected_sdiff_singleton z).nonempty hconn.isPreconnected
  · have hp : p ∈ C ∩ D := h ▸ mem_singleton p
    rw [union_sdiff_distrib]
    exact (hC.isPathConnected_sdiff_singleton z).isConnected.union
      ⟨p, ⟨hp.1, hz.symm⟩, hp.2, hz.symm⟩ (hD.isPathConnected_sdiff_singleton z).isConnected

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
