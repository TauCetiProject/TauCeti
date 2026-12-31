/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Compactness.Compact
public import TauCeti.Topology.ConnectedComponents
public import TauCeti.Topology.FilledHull
public import Mathlib.Topology.Compactness.SigmaCompact
import TauCeti.Topology.Frontier

/-!
# Filled hulls in the bornology of relatively compact sets

This file specializes `TauCeti.filledHull` to the bornology of relatively compact sets in a
Hausdorff space (`TauCeti.relCompactFilledHull`). It records the structural facts used in the A3
hole-filling step (L4):

* a set lies in its filled hull, filling is monotone, and the filled hull of a closed set is closed;
* the frontier of the filled hull lies in the original set;
* if `K` is closed and `K ⊆ interior K'`, then `filledHull K ⊆ interior (filledHull K')`
  (strict nesting of filled hulls);
* every connected component of the complement of a filled hull has noncompact closure
  (the hole-filling property).

## Main results

* `TauCeti.relCompactFilledHull`: the filled hull for the bornology of relatively compact sets.
* `TauCeti.relCompactFilledHull_subset_interior`: strict nesting under `K ⊆ interior K'`.
* `TauCeti.not_isCompact_closure_connectedComponentIn_compl_relCompactFilledHull`: every
  complementary component of a filled hull has noncompact closure.
-/

public section

open Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- The filled hull of `K` for the bornology of relatively compact sets: `K` together with the
connected components of `Kᶜ` whose closure is compact. -/
@[expose]
def relCompactFilledHull (X : Type*) [TopologicalSpace X] [T2Space X] (K : Set X) : Set X :=
  @filledHull X _ (Bornology.relativelyCompact X) K

/-- Membership in the relatively compact filled hull: `x` lies in the filled hull exactly when the
closure of its component in `Kᶜ` is compact. -/
theorem mem_relCompactFilledHull_iff {K : Set X} {x : X} :
    x ∈ relCompactFilledHull X K ↔ IsCompact (closure (connectedComponentIn Kᶜ x)) := by
  let : Bornology X := Bornology.relativelyCompact X
  unfold relCompactFilledHull
  rw [mem_filledHull_iff, Bornology.relativelyCompact.isBounded_iff]

/-- A set lies in its relatively compact filled hull. -/
theorem subset_relCompactFilledHull (K : Set X) : K ⊆ relCompactFilledHull X K := by
  let : Bornology X := Bornology.relativelyCompact X
  change K ⊆ filledHull K
  exact subset_filledHull

/-- **Strict nesting of filled hulls.** If `K` and `K'` are closed and `K` lies in the interior of
`K'`, then the filled hull of `K` lies in the interior of the filled hull of `K'`. This is the
nesting `filledHull (K n) ⊆ interior (filledHull (K (n + 1)))` of the A3 construction. -/
theorem relCompactFilledHull_subset_interior [LocallyConnectedSpace X] {K K' : Set X}
    (hK : IsClosed K) (hsub : K ⊆ interior K') :
    relCompactFilledHull X K ⊆ interior (relCompactFilledHull X K') := by
  let : Bornology X := Bornology.relativelyCompact X
  change filledHull K ⊆ interior (filledHull K')
  have hmono : filledHull K ⊆ filledHull K' := filledHull_mono (hsub.trans interior_subset)
  have hd : Disjoint (frontier (filledHull K)) (frontier (filledHull K')) := by
    refine Set.disjoint_left.mpr fun x hxK hxK' => ?_
    have hxint : x ∈ interior K' := hsub (hK.frontier_filledHull_subset hxK)
    have hxfr : x ∈ frontier K' := frontier_filledHull_subset_frontier hxK'
    exact (mem_interior_iff_notMem_frontier (interior_subset hxint)).mp hxint hxfr
  exact subset_closure.trans (closure_subset_interior_of_subset_of_disjoint_frontier hmono hd)

/-- **Complementary components of a filled hull are noncompact.** If `x` lies outside the
relatively compact filled hull of `K`, the closure of its component in the complement of the
filled hull is not compact. -/
theorem not_isCompact_closure_connectedComponentIn_compl_relCompactFilledHull {K : Set X} {x : X}
    (hx : x ∉ relCompactFilledHull X K) :
    ¬IsCompact (closure (connectedComponentIn (relCompactFilledHull X K)ᶜ x)) := by
  let : Bornology X := Bornology.relativelyCompact X
  have hxK : x ∈ Kᶜ := fun hk => hx (subset_relCompactFilledHull K hk)
  have hxU : x ∈ connectedComponentIn Kᶜ x := mem_connectedComponentIn hxK
  have hnotK : ¬IsCompact (closure (connectedComponentIn Kᶜ x)) := by
    intro hcomp
    exact hx (mem_relCompactFilledHull_iff.mpr hcomp)
  have hsub : (relCompactFilledHull X K)ᶜ ⊆ Kᶜ :=
    compl_subset_compl.mpr (subset_relCompactFilledHull K)
  have hEq : connectedComponentIn (relCompactFilledHull X K)ᶜ x =
      connectedComponentIn Kᶜ x := by
    refine connectedComponentIn_eq_of_mem_of_subset hsub hxU fun _ hy hyL => ?_
    exact hx ((mem_filledHull_iff_of_mem_connectedComponentIn hy).mp hyL)
  rw [hEq]
  exact hnotK

/-- **The filled hull of a connected set is connected.** In a preconnected, locally connected
Hausdorff space without compact connected components, filling in the relatively compact
complementary components of a connected closed set `K` produces a preconnected set. Every compact
complementary component of `K` has closure meeting `K`, so the filled hull is a union of connected
sets all meeting the connected set `K`. -/
theorem isPreconnected_relCompactFilledHull [LocallyConnectedSpace X] [PreconnectedSpace X]
    (hX : ∀ x : X, ¬IsCompact (connectedComponent x)) {K : Set X} (hK : IsClosed K)
    (hKpre : IsPreconnected K) :
    IsPreconnected (relCompactFilledHull X K) := by
  let : Bornology X := Bornology.relativelyCompact X
  set S := relCompactFilledHull X K
  by_cases hS : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hS
    have hKne : K.Nonempty := by
      by_contra hKne
      have hKempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
      have hcomp := mem_relCompactFilledHull_iff.mp hx₀
      have hcomp' : IsCompact (closure (connectedComponent x₀)) := by
        simpa [hKempty, connectedComponentIn_univ] using hcomp
      have hcomp'' : IsCompact (connectedComponent x₀) := by
        rwa [isClosed_connectedComponent.closure_eq] at hcomp'
      exact hX x₀ hcomp''
    have hKsub : ∀ x ∈ S, K ⊆ connectedComponentIn S x := by
      intro x hxS
      by_cases hxK : x ∈ K
      · exact hKpre.subset_connectedComponentIn hxK (subset_relCompactFilledHull K)
      · have hxKc : x ∈ Kᶜ := fun h => hxK h
        set U := connectedComponentIn Kᶜ x
        have hxU : x ∈ U := mem_connectedComponentIn hxKc
        have hUsubS : U ⊆ S := fun z hzU =>
          (mem_filledHull_iff_of_mem_connectedComponentIn hzU).mpr hxS
        have hmeet : (closure U ∩ K).Nonempty := by
          obtain ⟨a, ha⟩ := nonempty_frontier_connectedComponentIn_compl (A := K) hKne hxKc
          exact ⟨a, frontier_subset_closure ha,
            hK.frontier_subset (frontier_connectedComponentIn_compl_subset_frontier x ha)⟩
        have hclsubS : closure U ⊆ S := by
          have hSclosed : IsClosed S := by
            let : Bornology X := Bornology.relativelyCompact X
            change IsClosed (filledHull K)
            exact hK.isClosed_filledHull
          exact closure_minimal hUsubS hSclosed
        obtain ⟨y, hycl, hyK⟩ := hmeet
        have hclpre : IsPreconnected (closure U) :=
          (isPreconnected_connectedComponentIn (F := Kᶜ) (x := x)).closure
        have hpre : IsPreconnected (K ∪ closure U) :=
          hKpre.union' ⟨y, hyK, hycl⟩ hclpre
        have hsub : K ∪ closure U ⊆ connectedComponentIn S x :=
          hpre.subset_connectedComponentIn (x := x) (Or.inr (subset_closure hxU))
            (union_subset (subset_relCompactFilledHull K) hclsubS)
        exact fun k hk => hsub (Or.inl hk)
    obtain ⟨k, hk⟩ := hKne
    exact isPreconnected_of_forall k fun x hxS =>
      ⟨connectedComponentIn S x, connectedComponentIn_subset S x, hKsub x hxS hk,
        mem_connectedComponentIn hxS, isPreconnected_connectedComponentIn⟩
  · have hSempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    rw [hSempty]
    exact isPreconnected_empty

/-- The relatively compact filled hull of a compact set is compact, in a locally compact locally
connected Hausdorff space without compact connected components. -/
theorem isCompact_relCompactFilledHull [LocallyConnectedSpace X] [WeaklyLocallyCompactSpace X]
    (hX : ∀ x : X, ¬IsCompact (connectedComponent x)) {K : Set X} (hK : IsCompact K) :
    IsCompact (relCompactFilledHull X K) := by
  have hcompact := hK.isCompact_setOf_isCompact_closure_connectedComponentIn_compl hX
  have hset : {x | IsCompact (closure (connectedComponentIn Kᶜ x))} =
      relCompactFilledHull X K := by
    ext x
    change IsCompact (closure (connectedComponentIn Kᶜ x)) ↔ x ∈ relCompactFilledHull X K
    rw [mem_relCompactFilledHull_iff]
  rwa [hset] at hcompact

/-- The relatively compact filled hull of a nonempty preconnected closed set is connected. -/
theorem isConnected_relCompactFilledHull [LocallyConnectedSpace X] [PreconnectedSpace X]
    (hX : ∀ x : X, ¬IsCompact (connectedComponent x)) {K : Set X} (hK : IsClosed K)
    (hKpre : IsPreconnected K) (hKne : K.Nonempty) :
    IsConnected (relCompactFilledHull X K) :=
  ⟨hKne.mono (subset_relCompactFilledHull K),
    isPreconnected_relCompactFilledHull hX hK hKpre⟩

/-- Package the filled hulls of a compact exhaustion as a `CompactExhaustion`: compactness is
`isCompact_relCompactFilledHull` and strict nesting is `relCompactFilledHull_subset_interior`.
This is the shared construction of the L4 hole-filling step of A3; connectedness and frontier
facts about the hulls are supplied separately by `isConnected_relCompactFilledHull` and
`IsClosed.frontier_filledHull_subset`, and interior base-point membership by `interior_mono`. -/
@[expose]
noncomputable def filledHullCompactExhaustion [LocallyConnectedSpace X]
    [PreconnectedSpace X] [WeaklyLocallyCompactSpace X] [NoncompactSpace X]
    (K : CompactExhaustion X) : CompactExhaustion X where
  toFun n := relCompactFilledHull X (K n)
  isCompact' n :=
    isCompact_relCompactFilledHull (fun x => TauCeti.not_isCompact_connectedComponent (x := x))
      (K.isCompact n)
  subset_interior_succ' n :=
    relCompactFilledHull_subset_interior (K.isCompact n).isClosed (K.subset_interior_succ n)
  iUnion_eq' := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨m, hm⟩ := K.exists_mem x
    exact ⟨m, subset_relCompactFilledHull (K m) hm⟩

end TauCeti
