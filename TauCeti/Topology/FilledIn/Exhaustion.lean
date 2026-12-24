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

This file studies `TauCeti.fillIn Ω K` for open sets `Ω`, in particular the filled hull
`TauCeti.fillIn univ K` in the whole space: filling `K` adds the connected components of `Kᶜ`
whose closures are compact. The basic API of `fillIn` lives in
`TauCeti/Topology/FilledIn/Basic.lean`: membership (`TauCeti.mem_fillIn_univ_iff`), closedness
(`IsClosed.fillIn`), openness of `fillIn Ω K \ K` (`IsOpen.isOpen_fillIn_sdiff`), frontier
containment (`IsClosed.frontier_fillIn_subset` and `IsClosed.frontier_fillIn_subset_frontier`), the
bridge `Set.fillIn_univ_eq_filledHull_relativelyCompact` to `TauCeti.filledHull` for the bornology
of relatively compact sets, and the hole-filling property
`TauCeti.not_isCompact_closure_connectedComponentIn_compl_fillIn_univ`. This file records the
structural facts about filled hulls in open sets needed for hole-filling exhaustions:

* in a locally connected space, for open `Ω`, if `K` is closed and `K ⊆ interior K'`, then
  `fillIn Ω K ⊆ interior (fillIn Ω K')` (strict nesting of filled hulls);
* in a preconnected, locally connected space, if `Ω \ K` is open, the filling of a preconnected
  set is preconnected (`IsPreconnected.fillIn`), and that of a connected set is connected
  (`IsConnected.fillIn`);
* in a locally compact, locally connected Hausdorff space with no compact connected component,
  the filling of a compact set in an open set is compact (`TauCeti.isCompact_fillIn`);
* in a locally compact, locally connected Hausdorff space with no compact connected component, the
  stages `fillIn univ (K n)` of a compact exhaustion `K` form a compact exhaustion
  (`CompactExhaustion.fillIn`).

## Main results

* `IsClosed.fillIn_subset_interior_fillIn`: strict nesting under `K ⊆ interior K'` for closed `K`
  in an open set `Ω`.
* `IsPreconnected.fillIn`, `IsConnected.fillIn` and `TauCeti.isCompact_fillIn`: connectedness and
  compactness of fillings in an open set.
* `CompactExhaustion.fillIn` and `CompactExhaustion.fillIn_apply`: in a locally compact, locally
  connected Hausdorff space with no compact connected component, filling every stage of a compact
  exhaustion in the whole space.
-/

public section

open Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- **Strict nesting of filled hulls.** In a locally connected space, for an open set `Ω`, if `K`
is closed and lies in the interior of `K'`, then `fillIn Ω K` lies in the interior of
`fillIn Ω K'`. Only `K` is required to be closed. -/
theorem _root_.IsClosed.fillIn_subset_interior_fillIn [LocallyConnectedSpace X] {K K' Ω : Set X}
    (hK : IsClosed K) (hΩ : IsOpen Ω) (hsub : K ⊆ interior K') :
    fillIn Ω K ⊆ interior (fillIn Ω K') := by
  have hle : fillIn Ω K ⊆ fillIn Ω K' :=
    (fillIn Ω).monotone (hsub.trans interior_subset)
  refine subset_closure.trans (closure_subset_interior_of_subset_of_disjoint_frontier hle ?_)
  rw [Set.disjoint_left]
  intro x hxfr hxfr'
  have hxK : x ∈ K := hK.frontier_fillIn_subset hΩ hxfr
  have hxint : x ∈ interior (fillIn Ω K') :=
    interior_mono ((fillIn Ω).le_closure K') (hsub hxK)
  exact Set.disjoint_left.mp disjoint_interior_frontier hxint hxfr'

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
      set U := connectedComponentIn Kᶜ y
      have hyU : y ∈ U := mem_connectedComponentIn hyKc
      have hUsubS : U ⊆ TauCeti.fillIn Ω K :=
        connectedComponentIn_compl_subset_fillIn hΩK hyS
      have hUpre : IsPreconnected U := isPreconnected_connectedComponentIn
      -- The closure of `U` meets the frontier of `K`, where `K ∪ U` attaches.
      obtain ⟨a, haCl, haFront⟩ :=
        exists_mem_closure_connectedComponentIn_compl_inter_frontier ⟨k, hkK⟩ hyKc
      have haKU : a ∈ K ∪ U := by
        by_cases haK : a ∈ K
        · exact Or.inl haK
        · exact Or.inr ((closure_connectedComponentIn_inter_self Kᶜ y).subset
            ⟨haCl, by simpa using haK⟩)
      have hpre : IsPreconnected (K ∪ U) := by
        have hKa : IsPreconnected (insert a K) :=
          hKpre.subset_closure (subset_insert a K)
            (insert_subset (frontier_subset_closure haFront) subset_closure)
        have h := hKa.union_of_mem_of_mem_closure hUpre (mem_insert_iff.mpr (Or.inl rfl)) haCl
        rwa [insert_union, insert_eq_of_mem haKU] at h
      exact ⟨K ∪ U, union_subset ((TauCeti.fillIn Ω).le_closure K) hUsubS, Or.inl hkK,
        Or.inr hyU, hpre⟩
  · have hKempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
    subst K
    rcases fillIn_empty_eq_empty_or_univ (by simpa using hΩK) with hS | hS
    · rw [hS]
      exact isPreconnected_empty
    · rw [hS]
      exact isPreconnected_univ

/-- The filled hull of a compact set in the whole space is compact, in a locally compact, locally
connected Hausdorff space without compact connected components. -/
private theorem isCompact_fillIn_univ [T2Space X] [LocallyConnectedSpace X]
    [WeaklyLocallyCompactSpace X] (hX : ∀ x : X, ¬IsCompact (connectedComponent x)) {K : Set X}
    (hK : IsCompact K) : IsCompact (fillIn univ K) := by
  have h : fillIn univ K = {x | IsCompact (closure (connectedComponentIn Kᶜ x))} :=
    Set.ext fun _ => mem_fillIn_univ_iff
  rw [h]
  exact hK.isCompact_setOf_isCompact_closure_connectedComponentIn_compl hX

/-- The filling of a compact set in an open set is compact, in a locally compact, locally connected
Hausdorff space without compact connected components. -/
theorem isCompact_fillIn [T2Space X] [LocallyConnectedSpace X] [WeaklyLocallyCompactSpace X]
    (hX : ∀ x : X, ¬IsCompact (connectedComponent x)) {K Ω : Set X} (hK : IsCompact K)
    (hΩ : IsOpen Ω) : IsCompact (fillIn Ω K) :=
  (isCompact_fillIn_univ hX hK).of_isClosed_subset (hK.isClosed.fillIn hΩ)
    (fillIn_subset_fillIn_univ (hΩ.sdiff hK.isClosed))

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
connected Hausdorff space `X` with no compact connected component (`hX`). The resulting stages
are `TauCeti.fillIn univ (K n)`, which are compact by `TauCeti.isCompact_fillIn`, strictly nested
by `IsClosed.fillIn_subset_interior_fillIn`, and still cover the space. The hypothesis `hX` that
no connected component of `X` is compact is what makes each filled stage compact: filling a
compact set in a locally connected space can otherwise produce a noncompact filled hull. -/
noncomputable def fillIn (K : CompactExhaustion X)
    (hX : ∀ x : X, ¬IsCompact (connectedComponent x)) : CompactExhaustion X where
  toFun n := TauCeti.fillIn univ (K n)
  isCompact' n := TauCeti.isCompact_fillIn hX (K.isCompact n) isOpen_univ
  subset_interior_succ' n :=
    (K.isCompact n).isClosed.fillIn_subset_interior_fillIn isOpen_univ (K.subset_interior_succ n)
  iUnion_eq' := by
    refine subset_antisymm (subset_univ _) ?_
    calc univ = ⋃ n, K n := K.iUnion_eq.symm
      _ ⊆ ⋃ n, TauCeti.fillIn univ (K n) :=
        iUnion_mono fun n => (TauCeti.fillIn univ).le_closure (K n)

/-- The `n`-th stage of `K.fillIn hX` is `TauCeti.fillIn univ (K n)`. -/
@[simp]
theorem fillIn_apply (K : CompactExhaustion X)
    (hX : ∀ x : X, ¬IsCompact (connectedComponent x)) (n : ℕ) :
    K.fillIn hX n = TauCeti.fillIn univ (K n) := by
  rw [← CompactExhaustion.toFun_eq_coe (K := K.fillIn hX)]
  rfl

end CompactExhaustion
