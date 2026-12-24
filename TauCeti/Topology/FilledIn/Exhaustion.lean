/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FilledIn.Basic
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Frontier

/-!
# Filled hulls under the relatively compact bornology

This file studies `TauCeti.fillIn univ K` in the whole space: filling `K` adds the connected
components of `Kᶜ` whose closures are compact. The basic API of `fillIn` lives in
`TauCeti/Topology/FilledIn/Basic.lean`: membership (`TauCeti.mem_fillIn_univ_iff`), closedness
(`IsClosed.fillIn`), openness of `fillIn Ω K \ K` (`IsClosed.isOpen_fillIn_sdiff`), frontier
containment (`IsClosed.frontier_fillIn_subset`), the bridge
`Set.fillIn_univ_eq_filledHull_relativelyCompact` to `TauCeti.filledHull` for the bornology of
relatively compact sets, and the hole-filling property
`TauCeti.not_isCompact_closure_connectedComponentIn_compl_fillIn_univ`. This file records the
structural facts about filled hulls needed for hole-filling exhaustions:

* in a locally connected space, if `K` is closed and `K ⊆ interior K'`, then
  `fillIn univ K ⊆ interior (fillIn univ K')` (strict nesting of filled hulls);
* in a preconnected, locally connected space, the filled hull of a preconnected closed set is
  preconnected (`IsClosed.isPreconnected_fillIn_univ`), and that of a nonempty preconnected closed
  set is connected (`IsClosed.isConnected_fillIn_univ`);
* in a locally compact, locally connected Hausdorff space with no compact connected component,
  the filled hull of a compact set is compact (`TauCeti.isCompact_fillIn_univ`).

## Main results

* `IsClosed.fillIn_univ_subset_interior`: strict nesting under `K ⊆ interior K'` for closed `K`.
* `IsClosed.isPreconnected_fillIn_univ`, `IsClosed.isConnected_fillIn_univ` and
  `TauCeti.isCompact_fillIn_univ`: connectedness and compactness of filled hulls.
-/

public section

open Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- **Strict nesting of filled hulls.** If `K` is closed and `K` lies in the interior of `K'`,
then the filled hull of `K` lies in the interior of the filled hull of `K'`. Only `K` is required
to be closed. -/
theorem _root_.IsClosed.fillIn_univ_subset_interior [LocallyConnectedSpace X] {K K' : Set X}
    (hK : IsClosed K) (hsub : K ⊆ interior K') :
    fillIn univ K ⊆ interior (fillIn univ K') := by
  have hle : fillIn univ K ⊆ fillIn univ K' :=
    (fillIn univ).monotone (hsub.trans interior_subset)
  refine subset_closure.trans (closure_subset_interior_of_subset_of_disjoint_frontier hle ?_)
  rw [Set.disjoint_left]
  intro x hxfr hxfr'
  have hxK : x ∈ K := hK.frontier_fillIn_subset isOpen_univ hxfr
  have hxint : x ∈ interior (fillIn univ K') :=
    interior_mono ((fillIn univ).le_closure K') (hsub hxK)
  exact Set.disjoint_left.mp disjoint_interior_frontier hxint hxfr'

/-- **The filled hull of a preconnected closed set is preconnected.** In a preconnected, locally
connected space, filling in the relatively compact complementary components of a preconnected
closed set `K` produces a preconnected set. -/
theorem _root_.IsClosed.isPreconnected_fillIn_univ [LocallyConnectedSpace X] [PreconnectedSpace X]
    {K : Set X} (hK : IsClosed K) (hKpre : IsPreconnected K) :
    IsPreconnected (fillIn univ K) := by
  by_cases hKne : K.Nonempty
  · obtain ⟨k, hkK⟩ := hKne
    refine isPreconnected_of_forall k fun y hyS => ?_
    by_cases hyK : y ∈ K
    · exact ⟨K, (fillIn univ).le_closure K, hkK, hyK, hKpre⟩
    · have hyKc : y ∈ Kᶜ := hyK
      set U := connectedComponentIn Kᶜ y
      have hyU : y ∈ U := mem_connectedComponentIn hyKc
      have hUsubS : U ⊆ fillIn univ K := by
        intro z hz
        rw [mem_fillIn_univ_iff]
        rw [mem_fillIn_univ_iff] at hyS
        rwa [← connectedComponentIn_eq hz]
      have hUpre : IsPreconnected U := isPreconnected_connectedComponentIn
      -- The closure of `U` meets `K` at a frontier point of `K`.
      obtain ⟨a, haCl, haFront⟩ :=
        exists_mem_closure_connectedComponentIn_compl_inter_frontier ⟨k, hkK⟩ hyKc
      have haK : a ∈ K := hK.frontier_subset haFront
      have hpre : IsPreconnected (K ∪ U) :=
        hKpre.union_of_mem_of_mem_closure hUpre haK (by simpa [U] using haCl)
      exact ⟨K ∪ U, union_subset ((fillIn univ).le_closure K) hUsubS, Or.inl hkK,
        Or.inr hyU, hpre⟩
  · have hKempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
    subst K
    rcases fillIn_univ_empty_eq_empty_or_univ (X := X) with hS | hS
    · rw [hS]
      exact isPreconnected_empty
    · rw [hS]
      exact isPreconnected_univ

/-- The filled hull of a compact set is compact, in a locally compact, locally connected Hausdorff
space without compact connected components. -/
theorem isCompact_fillIn_univ [T2Space X] [LocallyConnectedSpace X] [WeaklyLocallyCompactSpace X]
    (hX : ∀ x : X, ¬IsCompact (connectedComponent x)) {K : Set X} (hK : IsCompact K) :
    IsCompact (fillIn univ K) := by
  let : Bornology X := .relativelyCompact X
  rw [Set.fillIn_univ_eq_filledHull_relativelyCompact]
  have hset : {x | IsCompact (closure (connectedComponentIn Kᶜ x))} = filledHull K := by
    ext x
    rw [mem_filledHull_iff, Bornology.relativelyCompact.isBounded_iff]
    simp only [Set.mem_ofPred_eq]
  rw [← hset]
  exact hK.isCompact_setOf_isCompact_closure_connectedComponentIn_compl hX

/-- The filled hull of a nonempty preconnected closed set is connected. -/
theorem _root_.IsClosed.isConnected_fillIn_univ [LocallyConnectedSpace X] [PreconnectedSpace X]
    {K : Set X} (hK : IsClosed K) (hKpre : IsPreconnected K) (hKne : K.Nonempty) :
    IsConnected (fillIn univ K) :=
  ⟨hKne.mono ((fillIn univ).le_closure K), hK.isPreconnected_fillIn_univ hKpre⟩

end TauCeti
