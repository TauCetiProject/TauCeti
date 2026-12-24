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
# Fillings in open sets and filled compact exhaustions

This file studies `TauCeti.fillIn Ω K` when `Ω \ K` is open, in particular the filled hull
`TauCeti.fillIn univ K` in the whole space: filling `K` adds the connected components of `Ω \ K`
whose closures are compact subsets of `Ω`. The basic API of `fillIn` lives in
`TauCeti/Topology/FilledIn/Basic.lean`: membership (`TauCeti.mem_fillIn_univ_iff`), closedness
(`IsClosed.fillIn`), openness of `fillIn Ω K \ K` (`IsOpen.isOpen_fillIn_sdiff`), frontier
containment (`IsClosed.frontier_fillIn_subset` and `IsOpen.frontier_fillIn_subset_frontier`), the
bridge `TauCeti.fillIn_univ_eq_filledHull_relativelyCompact` to `TauCeti.filledHull` for the
bornology of relatively compact sets, and the hole-filling property
`TauCeti.not_isCompact_closure_connectedComponentIn_compl_fillIn_univ`. This file records the
structural facts about fillings in open sets needed for hole-filling exhaustions:

* in a locally connected space, if `Ω \ K` is open and `K ⊆ interior K'`, then
  `fillIn Ω K ⊆ interior (fillIn Ω K')` (each filling lies in the interior of the next);
* in a preconnected, locally connected space, if `Ω \ K` is open, the filling of a preconnected
  set is preconnected (`IsPreconnected.fillIn`), and that of a connected set is connected
  (`IsConnected.fillIn`);
* in a locally compact, locally connected Hausdorff space in which every compact connected
  component meets `K`, the filling of a compact set `K` in a set `Ω` with `Ω \ K` open is compact
  (`TauCeti.isCompact_fillIn`);
* in a locally compact, locally connected Hausdorff space in which every compact connected
  component meets each stage `K n`, the stages `fillIn univ (K n)` of a compact exhaustion `K` form
  a compact exhaustion (`CompactExhaustion.fillIn`).

## Main results

* `IsOpen.fillIn_subset_interior_fillIn`: each filling lies in the interior of the next whenever
  `K ⊆ interior K'` and `Ω \ K` is open.
* `IsPreconnected.fillIn`, `IsConnected.fillIn` and `TauCeti.isCompact_fillIn`: connectedness and
  compactness of fillings when `Ω \ K` is open.
* `CompactExhaustion.fillIn` and `CompactExhaustion.fillIn_apply`: in a locally compact, locally
  connected Hausdorff space in which every compact connected component meets each stage, filling
  every stage of a compact exhaustion in the whole space.
-/

public section

open Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- **Nesting of fillings.** In a locally connected space, if `Ω \ K` is open and `K` lies in the
interior of `K'`, then `fillIn Ω K` lies in the interior of `fillIn Ω K'`. -/
theorem _root_.IsOpen.fillIn_subset_interior_fillIn [LocallyConnectedSpace X] {K K' Ω : Set X}
    (hΩK : IsOpen (Ω \ K)) (hsub : K ⊆ interior K') :
    fillIn Ω K ⊆ interior (fillIn Ω K') := by
  intro z hz
  by_cases hzK : z ∈ K
  · -- Points of `K` are interior points already in `K' ⊆ fillIn Ω K'`.
    exact interior_mono ((fillIn Ω).le_closure K') (hsub hzK)
  · -- The remaining points of `fillIn Ω K` form the open set `fillIn Ω K \ K`, which lies in
    -- `fillIn Ω K'` by monotonicity.
    have hFopen : IsOpen (fillIn Ω K \ K) := hΩK.isOpen_fillIn_sdiff
    have hFsub : fillIn Ω K \ K ⊆ fillIn Ω K' :=
      sdiff_subset.trans ((fillIn Ω).monotone (hsub.trans interior_subset))
    exact interior_maximal hFsub hFopen ⟨hz, hzK⟩

/-- A nonempty preconnected set `K` together with any component `U` of `Kᶜ` is preconnected: the
closure of `U` meets the frontier of `K`, where `U` attaches to `K`. -/
private theorem isPreconnected_union_connectedComponentIn_compl [LocallyConnectedSpace X]
    [PreconnectedSpace X] {K : Set X} (hKne : K.Nonempty) (hKpre : IsPreconnected K) {y : X}
    (hy : y ∈ Kᶜ) : IsPreconnected (K ∪ connectedComponentIn Kᶜ y) := by
  set U := connectedComponentIn Kᶜ y
  have hUpre : IsPreconnected U := isPreconnected_connectedComponentIn
  obtain ⟨a, haFront⟩ := nonempty_frontier_connectedComponentIn_compl hKne hy
  have haFrontK : a ∈ frontier K :=
    frontier_connectedComponentIn_compl_subset_frontier (A := K) y haFront
  have haCl : a ∈ closure U := frontier_subset_closure haFront
  have haKU : a ∈ K ∪ U := by
    by_cases haK : a ∈ K
    · exact Or.inl haK
    · exact Or.inr ((closure_connectedComponentIn_inter_self Kᶜ y).subset
        ⟨haCl, by simpa using haK⟩)
  have hKa : IsPreconnected (insert a K) :=
    hKpre.subset_closure (subset_insert a K)
      (insert_subset (frontier_subset_closure haFrontK) subset_closure)
  have h := hKa.union_of_mem_of_mem_closure hUpre (mem_insert_iff.mpr (Or.inl rfl)) haCl
  rwa [insert_union, insert_eq_of_mem haKU] at h

/-- **The filling of a preconnected set is preconnected.** In a preconnected, locally connected
space, if `Ω \ K` is open, filling in the relatively compact complementary components of a
preconnected set `K` in `Ω` produces a preconnected set. -/
theorem _root_.IsPreconnected.fillIn [LocallyConnectedSpace X] [PreconnectedSpace X]
    {K Ω : Set X} (hΩK : IsOpen (Ω \ K)) (hKpre : IsPreconnected K) :
    IsPreconnected (TauCeti.fillIn Ω K) := by
  by_cases hKne : K.Nonempty
  · obtain ⟨k, hkK⟩ := hKne
    refine isPreconnected_of_forall k fun y hyS => ?_
    by_cases hyK : y ∈ K
    · exact ⟨K, (TauCeti.fillIn Ω).le_closure K, hkK, hyK, hKpre⟩
    · have hyKc : y ∈ Kᶜ := hyK
      exact ⟨K ∪ connectedComponentIn Kᶜ y,
        union_subset ((TauCeti.fillIn Ω).le_closure K)
          (hΩK.connectedComponentIn_compl_subset_fillIn hyS),
        Or.inl hkK, Or.inr (mem_connectedComponentIn hyKc),
        isPreconnected_union_connectedComponentIn_compl ⟨k, hkK⟩ hKpre hyKc⟩
  · have hKempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
    subst K
    rcases (show IsOpen Ω from by simpa using hΩK).fillIn_empty_eq_empty_or_univ with hS | hS
    · rw [hS]
      exact isPreconnected_empty
    · rw [hS]
      exact isPreconnected_univ

/-- The filled hull of a compact set in the whole space is compact, in a locally compact, locally
connected Hausdorff space in which every compact connected component meets the set. -/
private theorem isCompact_fillIn_univ [T2Space X] [LocallyConnectedSpace X]
    [WeaklyLocallyCompactSpace X] {K : Set X} (hK : IsCompact K)
    (hX : ∀ x : X, IsCompact (connectedComponent x) → (connectedComponent x ∩ K).Nonempty) :
    IsCompact (fillIn univ K) := by
  have h : fillIn univ K = {x | IsCompact (closure (connectedComponentIn Kᶜ x))} :=
    Set.ext fun _ => mem_fillIn_univ_iff
  rw [h]
  exact hK.isCompact_setOf_isCompact_closure_connectedComponentIn_compl hX

/-- The filling of a compact set `K` in a set `Ω` with `Ω \ K` open is compact, in a locally
compact, locally connected Hausdorff space in which every compact connected component meets `K`. -/
theorem isCompact_fillIn [T2Space X] [LocallyConnectedSpace X] [WeaklyLocallyCompactSpace X]
    {K Ω : Set X} (hK : IsCompact K)
    (hX : ∀ x : X, IsCompact (connectedComponent x) → (connectedComponent x ∩ K).Nonempty)
    (hΩK : IsOpen (Ω \ K)) : IsCompact (fillIn Ω K) :=
  (isCompact_fillIn_univ hK hX).of_isClosed_subset (hK.isClosed.fillIn hΩK)
    hΩK.fillIn_subset_fillIn_univ

/-- In a preconnected, locally connected space, if `Ω \ K` is open, the filling of a connected set
is connected. -/
theorem _root_.IsConnected.fillIn [LocallyConnectedSpace X] [PreconnectedSpace X]
    {K Ω : Set X} (hΩK : IsOpen (Ω \ K)) (hK : IsConnected K) :
    IsConnected (TauCeti.fillIn Ω K) :=
  ⟨hK.nonempty.mono ((TauCeti.fillIn Ω).le_closure K), hK.isPreconnected.fillIn hΩK⟩

end TauCeti

namespace CompactExhaustion

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyConnectedSpace X]
  [WeaklyLocallyCompactSpace X]

/-- Fill every stage of a compact exhaustion in the whole space, in a locally compact, locally
connected Hausdorff space `X` in which every compact connected component meets each stage `K n`
(`hX`). The resulting stages are `TauCeti.fillIn univ (K n)`, which are compact by
`TauCeti.isCompact_fillIn`, each lies in the interior of the next by
`IsOpen.fillIn_subset_interior_fillIn`, and they still cover the space. The hypothesis `hX` on
compact connected components is the compactness condition of `TauCeti.isCompact_fillIn`. -/
noncomputable def fillIn (K : CompactExhaustion X)
    (hX : ∀ n x, IsCompact (connectedComponent x) → (connectedComponent x ∩ K n).Nonempty) :
    CompactExhaustion X where
  toFun n := TauCeti.fillIn univ (K n)
  isCompact' n :=
    TauCeti.isCompact_fillIn (K.isCompact n) (hX n) (isOpen_univ.sdiff (K.isCompact n).isClosed)
  subset_interior_succ' n :=
    (isOpen_univ.sdiff (K.isCompact n).isClosed).fillIn_subset_interior_fillIn
      (K.subset_interior_succ n)
  iUnion_eq' := by
    refine subset_antisymm (subset_univ _) ?_
    calc univ = ⋃ n, K n := K.iUnion_eq.symm
      _ ⊆ ⋃ n, TauCeti.fillIn univ (K n) :=
        iUnion_mono fun n => (TauCeti.fillIn univ).le_closure (K n)

/-- The `n`-th stage of `K.fillIn hX` is `TauCeti.fillIn univ (K n)`. -/
@[simp]
theorem fillIn_apply (K : CompactExhaustion X)
    (hX : ∀ n x, IsCompact (connectedComponent x) → (connectedComponent x ∩ K n).Nonempty)
    (n : ℕ) :
    K.fillIn hX n = TauCeti.fillIn univ (K n) := by
  rw [← CompactExhaustion.toFun_eq_coe (K := K.fillIn hX)]
  rfl

end CompactExhaustion
