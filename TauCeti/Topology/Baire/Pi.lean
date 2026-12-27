/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Perfect
import Mathlib.Topology.Baire.BaireMeasurable
import TauCeti.Topology.Perfect

/-!
# Generic families of points

A countable family of points `x : ι → X` of a topological space, chosen generically for the product
topology, avoids a given meagre set in each coordinate
(`TauCeti.setOf_forall_notMem_mem_residual`). If `X` is Hausdorff without isolated points, its
points are also pairwise distinct (`TauCeti.setOf_injective_mem_residual`).
-/

public section

open Filter Function Set Topology

namespace TauCeti

/-- **Generic families of points avoid meagre sets**: for meagre sets `s i ⊆ X i`, a generic point
of a countable product has no coordinate `x i` in `s i`. -/
theorem setOf_forall_notMem_mem_residual {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {s : ∀ i, Set (X i)} (hs : ∀ i, IsMeagre (s i)) :
    {x : ∀ i, X i | ∀ i, x i ∉ s i} ∈ residual (∀ i, X i) :=
  eventually_countable_forall.2 fun i ↦
    (hs i).preimage_of_isOpenMap (continuous_apply i) (isOpenMap_eval i)

/-- **Generic families of points are pairwise distinct** in a Hausdorff space without isolated
points. -/
theorem setOf_injective_mem_residual {ι X : Type*} [Countable ι] [TopologicalSpace X] [T2Space X]
    [PerfectSpace X] : {x : ι → X | Injective x} ∈ residual (ι → X) := by
  have h : ∀ᶠ x : ι → X in residual (ι → X), ∀ i j, i ≠ j → x i ≠ x j := by
    simp only [eventually_countable_forall]
    exact fun i j hij ↦ residual_of_dense_open
      (isOpen_ne_fun (continuous_apply i) (continuous_apply j)) (dense_setOf_apply_ne hij)
  filter_upwards [h] with x hx i j hxij using by_contra fun hij ↦ hx i j hij hxij

end TauCeti
