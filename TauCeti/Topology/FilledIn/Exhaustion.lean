/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FilledIn.Basic
import TauCeti.Topology.ConnectedComponents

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
  component contained in `Ω` meets `K`, the filling of a compact set `K` in a set `Ω` with
  `Ω \ K` open is compact
  (`IsCompact.fillIn_of_forall_isCompact_connectedComponent_inter_nonempty`);
* in a locally compact, locally connected Hausdorff space in which every compact connected
  component meets each stage `K n`, the stages `fillIn univ (K n)` of a compact exhaustion `K` form
  a compact exhaustion (`CompactExhaustion.fillIn`).

## Main results

* `IsOpen.fillIn_subset_interior_fillIn`: each filling lies in the interior of the next whenever
  `K ⊆ interior K'` and `Ω \ K` is open.
* `IsPreconnected.fillIn`, `IsConnected.fillIn` and
  `IsCompact.fillIn_of_forall_isCompact_connectedComponent_inter_nonempty`: connectedness and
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
        hKpre.union_connectedComponentIn_compl ⟨k, hkK⟩ hyKc⟩
  · have hKempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
    subst K
    rcases (show IsOpen Ω from by simpa using hΩK).fillIn_empty_eq_empty_or_univ with hS | hS
    · rw [hS]
      exact isPreconnected_empty
    · rw [hS]
      exact isPreconnected_univ

/-- **The filling of a compact set is compact.** In a locally compact, locally connected Hausdorff
space, let `K` be compact and `Ω` a set with `Ω \ K` open. If every compact connected component
contained in `Ω` meets `K`, then `fillIn Ω K` is compact. -/
theorem _root_.IsCompact.fillIn_of_forall_isCompact_connectedComponent_inter_nonempty
    [T2Space X] [LocallyConnectedSpace X] [WeaklyLocallyCompactSpace X]
    {K Ω : Set X} (hK : IsCompact K)
    (hΩK : IsOpen (Ω \ K))
    (hX : ∀ x : X, connectedComponent x ⊆ Ω → IsCompact (connectedComponent x) →
      (connectedComponent x ∩ K).Nonempty) : IsCompact (TauCeti.fillIn Ω K) := by
  set B := {x : X | IsCompact (closure (connectedComponentIn Kᶜ x))}
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  obtain ⟨F, hF⟩ := TauCeti.exists_finset_connectedComponentIn_compl_eq hK.isClosed hL hKL
  classical
  -- Points of `fillIn Ω K` outside `L` lie in one of the finitely many bounded complementary
  -- components crossing `frontier L`.
  have hcover : TauCeti.fillIn Ω K ⊆
      L ∪ ⋃ z ∈ F.filter (· ∈ B), closure (connectedComponentIn Kᶜ z) := by
    intro x hx
    by_cases hxL : x ∈ L
    · exact Or.inl hxL
    rcases mem_fillIn_iff.mp hx with hxK | ⟨hxΩK, hcpt, hsub⟩
    · exact Or.inl (interior_subset (hKL hxK))
    have hCeq : connectedComponentIn (Ω \ K) x = connectedComponentIn Kᶜ x :=
      connectedComponentIn_sdiff_eq_of_closure_subset hΩK hxΩK hsub
    have hxC : x ∈ connectedComponentIn Kᶜ x :=
      hCeq ▸ mem_connectedComponentIn hxΩK
    by_cases hmeet : (connectedComponentIn Kᶜ x ∩ frontier L).Nonempty
    · obtain ⟨z, hzF, hzC⟩ := hF x hmeet
      have hzB : z ∈ B := by
        change IsCompact (closure (connectedComponentIn Kᶜ z))
        rw [hzC, ← hCeq]
        exact hcpt
      refine Or.inr (mem_iUnion₂.2 ⟨z, Finset.mem_filter.2 ⟨hzF, hzB⟩, ?_⟩)
      rw [hzC, ← hCeq]
      exact subset_closure (mem_connectedComponentIn hxΩK)
    · -- Otherwise the component is clopen and contains the whole component of `x` in `X`, which is
      -- a compact connected component of `X` contained in `Ω`: it must meet `K`.
      have hClopen : IsClopen (connectedComponentIn Kᶜ x) :=
        isClopen_connectedComponentIn_compl hK.isClosed hKL hxL hmeet
      have hDsubC : connectedComponent x ⊆ connectedComponentIn Kᶜ x :=
        hClopen.connectedComponent_subset hxC
      have hCΩ : connectedComponentIn Kᶜ x ⊆ Ω := by
        rw [← hCeq]
        exact (connectedComponentIn_subset (Ω \ K) x).trans sdiff_subset
      have hDcomp : connectedComponent x ⊆ closure (connectedComponentIn (Ω \ K) x) := by
        rw [hCeq]
        exact hDsubC.trans subset_closure
      obtain ⟨z, hzD, hzK⟩ := hX x (hDsubC.trans hCΩ)
        (hcpt.of_isClosed_subset isClosed_connectedComponent hDcomp)
      exfalso
      exact (connectedComponentIn_subset Kᶜ x (hDsubC hzD)) hzK
  refine IsCompact.of_isClosed_subset ?_ (hK.isClosed.fillIn hΩK) hcover
  exact hL.union ((F.filter (· ∈ B)).isCompact_biUnion fun z hz => (Finset.mem_filter.1 hz).2)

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
`IsCompact.fillIn_of_forall_isCompact_connectedComponent_inter_nonempty`, each lies in the interior
of the next by `IsOpen.fillIn_subset_interior_fillIn`, and they still cover the space. The
hypothesis `hX` on compact connected components is the compactness condition of
`IsCompact.fillIn_of_forall_isCompact_connectedComponent_inter_nonempty`. -/
noncomputable def fillIn (K : CompactExhaustion X)
    (hX : ∀ n x, IsCompact (connectedComponent x) → (connectedComponent x ∩ K n).Nonempty) :
    CompactExhaustion X where
  toFun n := TauCeti.fillIn univ (K n)
  isCompact' n :=
    (K.isCompact n).fillIn_of_forall_isCompact_connectedComponent_inter_nonempty
      (isOpen_univ.sdiff (K.isCompact n).isClosed) fun x _ hx => hX n x hx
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
