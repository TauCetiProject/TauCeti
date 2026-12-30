/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Paulo Duarte
-/
module

public import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.Topology.Frontier

/-!
# Frontiers of unions in locally connected spaces

The frontier of a finite union lies in the union of the frontiers
(`Set.Finite.frontier_biUnion_subset`). For infinite families this fails: the union of the points
`1 / n` of the real line has the frontier point `0`. In a locally connected space, the frontier of
an arbitrary union lies in the closure of the union of the frontiers
(`TauCeti.frontier_iUnion_subset_closure_iUnion_frontier`). So if all these frontiers lie in one
closed set, adding that set to the union makes it closed
(`IsClosed.union_iUnion_of_frontier_subset`).

Local connectedness is needed: in the space of rational numbers, the interval of positive rationals
is a union of clopen intervals, which have empty frontier, but its own frontier is `{0}`.

## Tags

frontier, locally connected, union
-/

public section

open Set

variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] {ι : Sort*}

/-- In a locally connected space, the frontier of a union of sets lies in the closure of the union
of their frontiers. -/
theorem TauCeti.frontier_iUnion_subset_closure_iUnion_frontier (u : ι → Set X) :
    frontier (⋃ i, u i) ⊆ closure (⋃ i, frontier (u i)) := by
  intro p hp
  by_contra hpF
  -- A connected neighbourhood `n` of `p` which misses all the frontiers meets some `u i`.
  obtain ⟨n, hn, hno, hpn, hnc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› p _
    (isClosed_closure.isOpen_compl.mem_nhds hpF)
  obtain ⟨q, hqn, hq⟩ := mem_closure_iff.1 hp.1 n hno hpn
  obtain ⟨i, hqi⟩ := mem_iUnion.1 hq
  -- So `n ⊆ u i`, and `p` is an interior point of the union.
  have hni : n ⊆ u i := hnc.isPreconnected.subset_of_disjoint_frontier
    (disjoint_left.2 fun z hz hzi ↦ hn hz (subset_closure (mem_iUnion.2 ⟨i, hzi⟩))) ⟨q, hqn, hqi⟩
  exact hp.2 (interior_maximal (hni.trans (subset_iUnion u i)) hno hpn)

/-- In a locally connected space, the union of a closed set `s` and of sets whose frontiers lie in
`s` is closed. -/
theorem IsClosed.union_iUnion_of_frontier_subset {s : Set X} {u : ι → Set X} (hs : IsClosed s)
    (h : ∀ i, frontier (u i) ⊆ s) : IsClosed (s ∪ ⋃ i, u i) := by
  have hfr : frontier (⋃ i, u i) ⊆ s :=
    (TauCeti.frontier_iUnion_subset_closure_iUnion_frontier u).trans
      (closure_minimal (iUnion_subset h) hs)
  rw [← closure_subset_iff_isClosed, closure_union, hs.closure_eq, closure_eq_self_union_frontier]
  exact union_subset subset_union_left (union_subset subset_union_right
    (hfr.trans subset_union_left))
