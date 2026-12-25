/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FilledIn.Basic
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
  component contained in `Ω` meets `K`, the filling of a compact set `K` in a set `Ω` with
  `Ω \ K` open is compact
  (`IsCompact.fillIn_of_forall_isCompact_connectedComponent_inter_nonempty`);
* in a preconnected, locally compact, locally connected Hausdorff space, the filling of a compact
  set in a set whose difference with it is open is compact (`IsCompact.fillIn`);
* in a locally compact, locally connected Hausdorff space in which every compact connected
  component meets each stage `K n`, the stages `fillIn univ (K n)` of a compact exhaustion `K` form
  a compact exhaustion (`CompactExhaustion.fillIn`).

## Main results

* `IsOpen.fillIn_subset_interior_fillIn`: each filling lies in the interior of the next whenever
  `K ⊆ interior K'` and `Ω \ K` is open.
* `IsPreconnected.fillIn`, `IsConnected.fillIn`,
  `IsCompact.fillIn_of_forall_isCompact_connectedComponent_inter_nonempty` and `IsCompact.fillIn`:
  connectedness and compactness of fillings when `Ω \ K` is open.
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
        hKpre.union_connectedComponentIn_compl y⟩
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
  refine hK.isCompact_of_isClosed_forall_isCompact_connectedComponent_inter_nonempty
    (hK.isClosed.fillIn hΩK) (fun x hx ↦ ?_) (fun x hx hxcpt ↦ ?_)
  · rcases mem_fillIn_iff.mp hx with hxK | ⟨hxΩK, hcpt, hsub⟩
    · rw [connectedComponentIn_eq_empty (by simpa using hxK), closure_empty]
      exact isCompact_empty
    · have hCeq : connectedComponentIn (Ω \ K) x = connectedComponentIn Kᶜ x :=
        connectedComponentIn_sdiff_eq_of_closure_subset hΩK hxΩK hsub
      rw [← hCeq]
      exact hcpt
  · rcases mem_fillIn_iff.mp hx with hxK | ⟨hxΩK, -, hsub⟩
    · exact ⟨x, mem_connectedComponent, hxK⟩
    · -- If the whole component of `x` lies in its component in `Ω \ K`, then it is compact and
      -- contained in `Ω`, so it meets `K`, contradicting its lying in `Kᶜ`.
      by_cases hDsubC : connectedComponent x ⊆ connectedComponentIn (Ω \ K) x
      · exfalso
        obtain ⟨z, hzD, hzK⟩ := hX x (hDsubC.trans
          ((connectedComponentIn_subset (Ω \ K) x).trans sdiff_subset)) hxcpt
        exact (connectedComponentIn_subset (Ω \ K) x (hDsubC hzD)).2 hzK
      -- Otherwise the component meets the frontier of its component in `Ω \ K`, which lies in `K`.
      · obtain ⟨y, hyD, hyC⟩ := not_subset.mp hDsubC
        obtain ⟨z, hzD, hzfr⟩ := IsPreconnected.inter_frontier_nonempty
          (isPreconnected_connectedComponent (x := x))
          (V := connectedComponentIn (Ω \ K) x)
          ⟨x, mem_connectedComponent, mem_connectedComponentIn hxΩK⟩
          ⟨y, hyD, hyC⟩
        exact ⟨z, hzD, frontier_connectedComponentIn_sdiff_subset hΩK hsub hzfr⟩

/-- **The filling of a compact set is compact.** In a preconnected, locally compact, locally
connected Hausdorff space, the filling of a compact set in a set whose difference with it is open is
compact. -/
theorem _root_.IsCompact.fillIn [T2Space X] [LocallyConnectedSpace X]
    [WeaklyLocallyCompactSpace X] [PreconnectedSpace X]
    {K Ω : Set X} (hK : IsCompact K) (hΩK : IsOpen (Ω \ K)) :
    IsCompact (TauCeti.fillIn Ω K) := by
  by_cases hKne : K.Nonempty
  · refine hK.fillIn_of_forall_isCompact_connectedComponent_inter_nonempty hΩK fun x _ _ ↦ ?_
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    obtain ⟨k, hk⟩ := hKne
    exact ⟨k, mem_univ k, hk⟩
  · have hKempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
    subst K
    rcases (show IsOpen Ω from by simpa using hΩK).fillIn_empty_eq_empty_or_univ with h | h
    · rw [h]; exact isCompact_empty
    · -- In the nonempty case `Ω = univ`, and compactness of the component of a point forces
      -- `univ` to be compact.
      have hΩ : Ω = univ := by
        refine Subset.antisymm (subset_univ Ω) ?_
        rw [← h]
        exact fillIn_subset (empty_subset Ω)
      rw [h]
      rcases isEmpty_or_nonempty X with hX | hX
      · rw [Set.univ_eq_empty_iff.2 hX]
        exact isCompact_empty
      · let x : X := Classical.choice hX
        have hx : x ∈ TauCeti.fillIn Ω (∅ : Set X) := by rw [h]; exact mem_univ x
        rcases mem_fillIn_iff.mp hx with hxempty | ⟨-, hcpt, -⟩
        · exact hxempty.elim
        · rw [hΩ, sdiff_empty, connectedComponentIn_univ,
            PreconnectedSpace.connectedComponent_eq_univ, closure_univ] at hcpt
          exact hcpt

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
