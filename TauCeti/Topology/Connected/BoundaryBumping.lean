/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Separation.Regular
import TauCeti.Topology.ConnectedComponents

/-!
# Boundary bumping

In a compact preconnected Hausdorff space, the closure of every connected component of a proper
subset `s` meets the closure of `sᶜ`. This is the boundary bumping theorem. The same holds in a
preconnected, locally connected space, without compactness and without a separation axiom.

## Main results

* `Ne.closure_connectedComponentIn_inter_closure_compl_nonempty_of_isCompact`: boundary bumping
  in a preconnected, locally compact Hausdorff space, for a component with compact closure.
* `Ne.closure_connectedComponentIn_inter_closure_compl_nonempty`: boundary bumping in a compact
  preconnected Hausdorff space.
* `IsClosed.connectedComponentIn_inter_frontier_nonempty`,
  `Ne.closure_connectedComponentIn_inter_frontier_nonempty` and
  `Ne.connectedComponentIn_closure_inter_frontier_nonempty`: the forms with the frontier of
  `s`, for a component of a closed set, the closure of a component of any set, and a component of
  the closure.
* `IsClosed.exists_isClosed_isConnected_ssuperset`: a proper closed connected subset can be
  enlarged, as a closed connected set, inside any open set containing it.
* `Ne.closure_connectedComponentIn_inter_closure_compl_nonempty_of_locallyConnectedSpace`:
  boundary bumping in a preconnected, locally connected space.

## References

* K. Kuratowski, *Topology*, Volume II, Academic Press and PWN, 1968. §47, III, Theorems 1, 2, 4
  and 5, and §49, II, Theorem 19.
* J. G. Hocking and G. S. Young, *Topology*, Addison-Wesley, 1961. Theorem 2-16.
* E. L. McDowell and B. E. Wilder, *Boundary bumping in connected topological spaces*, in
  *Continuum Theory*, Lecture Notes in Pure and Applied Mathematics 230, Dekker, 2002, 237–244.
  Proposition 19.
-/

public section

open Set

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {s : Set X} {x : X}

/-- **Boundary bumping for a component with compact closure.** In a preconnected, locally compact
Hausdorff space, if the component of `x` in a proper subset `s` has compact closure, then this
closure meets the closure of `sᶜ`. -/
theorem _root_.Ne.closure_connectedComponentIn_inter_closure_compl_nonempty_of_isCompact
    [LocallyCompactSpace X] [PreconnectedSpace X] [T2Space X] (hs : s ≠ univ) (hx : x ∈ s)
    (hc : IsCompact (closure (connectedComponentIn s x))) :
    (closure (connectedComponentIn s x) ∩ closure sᶜ).Nonempty := by
  by_contra h
  have hcs : closure (connectedComponentIn s x) ⊆ interior s := by
    rw [interior_eq_compl_closure_compl]
    exact fun y hy hy' ↦ h ⟨y, hy, hy'⟩
  have hxi : x ∈ interior s := hcs (subset_closure (mem_connectedComponentIn hx))
  -- in the locally compact space `interior s`, the component of `x` is compact
  have : LocallyCompactSpace (interior s) := isOpen_interior.locallyCompactSpace
  have hcx : IsCompact (connectedComponentIn univ (⟨x, hxi⟩ : interior s)) := by
    rw [connectedComponentIn_univ, Topology.IsEmbedding.subtypeVal.isCompact_iff,
      ← connectedComponentIn_eq_image hxi, connectedComponentIn_eq_of_mem_of_subset
        interior_subset (mem_connectedComponentIn hx) (subset_closure.trans hcs)]
    rwa [← closure_connectedComponentIn_inter_self, inter_eq_left.mpr (hcs.trans interior_subset)]
  -- so it has a compact clopen neighbourhood `v` there, whose image is clopen in the whole space
  obtain ⟨v, hvo, hxv, hvc, hv⟩ :=
    isClosed_univ.exists_isOpen_isCompact_closure_disjoint_frontier hcx
  have hvcl : IsClosed v := (isClopen_iff_frontier_eq_empty.mpr (disjoint_univ.mp hv)).isClosed
  rw [hvcl.closure_eq] at hvc
  have hu := IsClopen.eq_univ ⟨(hvc.image continuous_subtypeVal).isClosed,
    isOpen_interior.isOpenMap_subtypeVal v hvo⟩
    ⟨x, mem_image_of_mem _ (hxv (mem_connectedComponentIn (mem_univ _)))⟩
  exact hs (univ_subset_iff.mp (hu ▸ (Subtype.coe_image_subset _ v).trans interior_subset))

/-- **Boundary bumping.** In a compact preconnected Hausdorff space, the closure of a component of a
proper subset `s` meets the closure of `sᶜ`. -/
theorem _root_.Ne.closure_connectedComponentIn_inter_closure_compl_nonempty [CompactSpace X]
    [PreconnectedSpace X] [T2Space X] (hs : s ≠ univ) (hx : x ∈ s) :
    (closure (connectedComponentIn s x) ∩ closure sᶜ).Nonempty :=
  hs.closure_connectedComponentIn_inter_closure_compl_nonempty_of_isCompact hx
    isClosed_closure.isCompact

/-- **Boundary bumping for the frontier.** In a compact preconnected Hausdorff space, the closure of
a component of a proper subset `s` meets the frontier of `s`. -/
theorem _root_.Ne.closure_connectedComponentIn_inter_frontier_nonempty [CompactSpace X]
    [PreconnectedSpace X] [T2Space X] (hs : s ≠ univ) (hx : x ∈ s) :
    (closure (connectedComponentIn s x) ∩ frontier s).Nonempty := by
  obtain ⟨y, hy, hy'⟩ := hs.closure_connectedComponentIn_inter_closure_compl_nonempty hx
  rw [frontier_eq_closure_inter_closure]
  exact ⟨y, hy, closure_mono (connectedComponentIn_subset s x) hy, hy'⟩

/-- **Boundary bumping for a closed set.** In a compact preconnected Hausdorff space, every
component of a proper closed subset `s` meets the frontier of `s`. -/
theorem _root_.IsClosed.connectedComponentIn_inter_frontier_nonempty [CompactSpace X]
    [PreconnectedSpace X] [T2Space X] (hsc : IsClosed s) (hs : s ≠ univ) (hx : x ∈ s) :
    (connectedComponentIn s x ∩ frontier s).Nonempty := by
  simpa only [hsc.connectedComponentIn.closure_eq] using
    hs.closure_connectedComponentIn_inter_frontier_nonempty hx

/-- In a compact preconnected Hausdorff space, every component of the closure of a proper subset `s`
meets the frontier of `s`. -/
theorem _root_.Ne.connectedComponentIn_closure_inter_frontier_nonempty [CompactSpace X]
    [PreconnectedSpace X] [T2Space X] (hs : s ≠ univ) (hx : x ∈ closure s) :
    (connectedComponentIn (closure s) x ∩ frontier s).Nonempty := by
  by_cases h : closure s = univ
  · rw [h, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ, univ_inter]
    exact nonempty_frontier_iff.mpr ⟨closure_nonempty_iff.mp ⟨x, hx⟩, hs⟩
  · exact (isClosed_closure.connectedComponentIn_inter_frontier_nonempty h hx).mono
      (inter_subset_inter_right _ frontier_closure_subset)

/-- In a compact preconnected Hausdorff space, a closed connected set `k`, not the whole space, is
strictly contained in a closed connected subset of any given open set containing `k`. -/
theorem _root_.IsClosed.exists_isClosed_isConnected_ssuperset [CompactSpace X]
    [PreconnectedSpace X] [T2Space X] {k u : Set X} (hkc : IsClosed k) (hk : IsConnected k)
    (hk' : k ≠ univ) (hu : IsOpen u) (hku : k ⊆ u) :
    ∃ l, IsClosed l ∧ IsConnected l ∧ k ⊂ l ∧ l ⊆ u := by
  obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem k).mp hk'
  obtain ⟨x, hx⟩ := hk.nonempty
  -- an open neighbourhood `w` of `k` whose closure lies in `u` and misses `y`
  obtain ⟨w, hwo, hkw, hwu⟩ := normal_exists_closure_subset hkc (hu.sdiff isClosed_singleton)
    (subset_sdiff_singleton hku hy)
  have hkw' : k ⊆ closure w := hkw.trans subset_closure
  have hkl := hk.isPreconnected.subset_connectedComponentIn hx hkw'
  -- the component of `closure w` containing `k` meets the frontier of `closure w`, and `k` does not
  obtain ⟨z, hzl, hz⟩ := isClosed_closure.connectedComponentIn_inter_frontier_nonempty
    (fun h ↦ (hwu (h ▸ mem_univ y)).2 rfl) (hkw' hx)
  exact ⟨connectedComponentIn (closure w) x, isClosed_closure.connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr (hkw' hx),
    ⟨hkl, fun h ↦ hz.2 (interior_maximal subset_closure hwo (hkw (h hzl)))⟩,
    (connectedComponentIn_subset _ _).trans (hwu.trans sdiff_subset)⟩

/-- **Boundary bumping in locally connected spaces.** In a preconnected, locally connected space,
the closure of a component of a proper subset `s` meets the closure of `sᶜ`. -/
theorem _root_.Ne.closure_connectedComponentIn_inter_closure_compl_nonempty_of_locallyConnectedSpace
    [PreconnectedSpace X] [LocallyConnectedSpace X] (hs : s ≠ univ) (hx : x ∈ s) :
    (closure (connectedComponentIn s x) ∩ closure sᶜ).Nonempty := by
  obtain ⟨p, hp⟩ : (frontier (connectedComponentIn s x)).Nonempty := by
    rw [← compl_compl s] at hx ⊢
    exact nonempty_frontier_connectedComponentIn_compl (nonempty_compl.mpr hs) hx
  exact ⟨p, frontier_subset_closure hp, by
    simpa only [closure_compl] using frontier_connectedComponentIn_subset_compl_interior x hp⟩

end TauCeti
