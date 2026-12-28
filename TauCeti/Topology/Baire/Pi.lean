/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Perfect
import Mathlib.Topology.Baire.BaireMeasurable
import TauCeti.Logic.Function.Extend
import TauCeti.Topology.Constructions.Pi
import TauCeti.Topology.Perfect

/-!
# Generic families of points

A countable family of points `x : ι → X` of a topological space, chosen generically for the product
topology, avoids a given meagre set in each coordinate
(`TauCeti.setOf_forall_notMem_mem_residual`). If `X` is Hausdorff without isolated points, its
points are also pairwise distinct (`TauCeti.setOf_injective_mem_residual`).

In a product of discrete spaces, prescribing the coordinates on a finite block of indices defines an
open set. Given infinitely many pairwise disjoint finite blocks, with prescribed coordinates on
each, the points that agree with the prescription on some block form a dense open set
(`TauCeti.isOpen_setOf_exists_forall_eq`, `TauCeti.dense_setOf_exists_forall_eq`). This is the
topological counterpart of the second Borel–Cantelli lemma, as used for generic extension
properties.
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

section Blocks

variable {ι τ : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  {κ : τ → Type*} {e : ∀ j, κ j → ι}

/-- In a product of spaces, the points that agree with a prescribed family `y j` on at least one of
the finite blocks `Set.range (e j)` form an open set, if the factors in the blocks are discrete. -/
theorem isOpen_setOf_exists_forall_eq [∀ j, Finite (κ j)] [∀ j a, DiscreteTopology (X (e j a))]
    (y : ∀ j a, X (e j a)) : IsOpen {x : ∀ i, X i | ∃ j, ∀ a, x (e j a) = y j a} := by
  simp only [ofPred_exists, ofPred_forall]
  exact isOpen_iUnion fun j ↦ isOpen_iInter_of_finite fun a ↦
    (isOpen_discrete {y j a}).preimage (continuous_apply (e j a))

/-- In a product of spaces, the points that agree with a prescribed family `y j` on at least one of
infinitely many pairwise disjoint blocks `Set.range (e j)` form a dense set: a finite set of indices
misses some block. -/
theorem dense_setOf_exists_forall_eq [Infinite τ] (hinj : ∀ j, Injective (e j))
    (he : Pairwise (Function.onFun Disjoint fun j ↦ range (e j))) (y : ∀ j a, X (e j a)) :
    Dense {x : ∀ i, X i | ∃ j, ∀ a, x (e j a) = y j a} := by
  refine fun x ↦ mem_closure_iff_nhds.2 fun U hU ↦ ?_
  obtain ⟨s, hs⟩ := exists_finset_forall_mem_of_mem_nhds hU
  -- Only finitely many of the disjoint blocks meet the finite set `s`.
  obtain ⟨j, hj⟩ : ∃ j, Disjoint (range (e j)) s := by
    by_contra! h
    choose f hf using fun j ↦ not_disjoint_iff.1 (h j)
    have hfi : Injective fun j ↦ (⟨f j, (hf j).2⟩ : s) := fun j k hjk ↦ by
      by_contra hne
      have hfjk : f j = f k := congrArg Subtype.val hjk
      exact disjoint_left.1 (he hne) (hf j).1 (hfjk ▸ (hf k).1 : f j ∈ range (e k))
    exact not_injective_infinite_finite _ hfi
  exact ⟨(hinj j).piExtend (y j) x,
    hs _ fun i hi ↦ (hinj j).piExtend_apply_of_notMem _ _ fun hij ↦ disjoint_left.1 hj hij hi,
    j, (hinj j).piExtend_apply _ _⟩

end Blocks

end TauCeti
