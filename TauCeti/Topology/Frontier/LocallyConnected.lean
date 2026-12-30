/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Paulo Duarte
-/
module

public import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Frontier

/-!
# Frontiers of unions and of components in locally connected spaces

The frontier of a finite union lies in the union of the frontiers
(`Set.Finite.frontier_biUnion_subset`). For infinite families this fails: the union of the points
`1 / n` of the real line has the frontier point `0`. In a locally connected space, the frontier of
an arbitrary union lies in the closure of the union of the frontiers
(`TauCeti.frontier_iUnion_subset_closure_iUnion_frontier`). So if all these frontiers lie in one
closed set, adding that set to the union makes it closed
(`IsClosed.union_iUnion_of_frontier_subset`).

Local connectedness is needed: in the space of rational numbers, the interval of positive rationals
is a union of clopen intervals, which have empty frontier, but its own frontier is `{0}`.

This is applied to the components of the complement of a set `s`. Suppose that each of them has its
frontier in one of two disjoint closed subsets `h`, `k` of `s`. Then the components fall into two
classes, and each class, together with `h` or with `k`, is closed. It follows that if two closed
sets `s` and `t` cover the space, `t` is preconnected and `s ∩ t` is not, then some component of
`sᶜ` has a frontier that is not preconnected.

## Main statements

* `TauCeti.frontier_iUnion_subset_closure_iUnion_frontier`: the frontier of a union lies in the
  closure of the union of the frontiers.
* `IsClosed.union_iUnion_of_frontier_subset`: the union of a closed set `s` and of sets whose
  frontiers lie in `s` is closed.
* `IsClosed.exists_isClosed_sides`: the two classes of components described above.
* `IsClosed.exists_not_isPreconnected_frontier_connectedComponentIn_compl`: the existence of a
  component whose frontier is not preconnected.

## References

* K. Kuratowski, _Topology_, Volume II, Academic Press, 1968, §57, II, Theorem 6
* A. H. Stone, _Incidence relations in unicoherent spaces_, Trans. Amer. Math. Soc. 65 (1949),
  427–447, Theorem 1

## Tags

frontier, locally connected, union, connected component
-/

public section

open Set TauCeti

variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] {ι : Sort*}

/-! ### Frontiers of unions -/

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

/-! ### Components of the complement of a set -/

variable {s t h k : Set X}

/-- In a locally connected space, let `h` and `k` be disjoint closed subsets of a set `s` such that
the frontier of every connected component of `sᶜ` lies in `h` or in `k`. Then there are disjoint
closed sets `a` and `b` which cover `sᶜ` and meet `s` exactly in `h` and in `k`. The hypotheses
imply that `s` is closed. -/
theorem IsClosed.exists_isClosed_sides (hh : IsClosed h) (hk : IsClosed k) (hhs : h ⊆ s)
    (hks : k ⊆ s) (hhk : Disjoint h k)
    (H : ∀ x ∉ s, frontier (connectedComponentIn sᶜ x) ⊆ h ∨
      frontier (connectedComponentIn sᶜ x) ⊆ k) :
    ∃ a b : Set X, IsClosed a ∧ IsClosed b ∧ Disjoint a b ∧ sᶜ ⊆ a ∪ b ∧ a ∩ s = h ∧
      b ∩ s = k := by
  -- `u p` is the union of the components of `sᶜ` whose frontier satisfies `p`.
  let u (p : Set X → Prop) : Set X :=
    ⋃ x : {x // x ∉ s ∧ p (frontier (connectedComponentIn sᶜ x))}, connectedComponentIn sᶜ x
  have hus (p) : Disjoint (u p) s := disjoint_left.2 fun z hz ↦ by
    obtain ⟨x, hzx⟩ := mem_iUnion.1 hz
    exact connectedComponentIn_subset _ _ hzx
  have hu (p) : Disjoint (u p) (u (¬ p ·)) := disjoint_left.2 fun z hzp hzq ↦ by
    obtain ⟨⟨x, _, hx⟩, hzx⟩ := mem_iUnion.1 hzp
    obtain ⟨⟨y, _, hy⟩, hzy⟩ := mem_iUnion.1 hzq
    rw [connectedComponentIn_eq hzx] at hx
    rw [connectedComponentIn_eq hzy] at hy
    exact hy hx
  have hside {l : Set X} (hls : l ⊆ s) (p) : (l ∪ u p) ∩ s = l := by
    rw [union_inter_distrib_right, (hus p).inter_eq, union_empty, inter_eq_left.2 hls]
  -- A component whose frontier is empty is put on the side of `h`.
  refine ⟨h ∪ u (· ⊆ h), k ∪ u (¬ · ⊆ h),
    hh.union_iUnion_of_frontier_subset fun x ↦ x.property.right,
    hk.union_iUnion_of_frontier_subset fun x ↦ (H x x.property.left).resolve_left x.property.right,
    ?_, fun x hx ↦ ?_, hside hhs (· ⊆ h), hside hks (¬ · ⊆ h)⟩
  · exact disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨hhk, (hus (¬ · ⊆ h)).symm.mono_left hhs⟩,
      disjoint_union_right.2 ⟨(hus (· ⊆ h)).mono_right hks, hu (· ⊆ h)⟩⟩
  · have hxx := mem_connectedComponentIn hx
    by_cases hxh : frontier (connectedComponentIn sᶜ x) ⊆ h
    · exact Or.inl (Or.inr (mem_iUnion.2 ⟨⟨x, hx, hxh⟩, hxx⟩))
    · exact Or.inr (Or.inr (mem_iUnion.2 ⟨⟨x, hx, hxh⟩, hxx⟩))

/-- In a locally connected space, let `s` and `t` be closed sets covering the space, with `t`
preconnected. If `s ∩ t` is not preconnected, then some connected component of `sᶜ` has a frontier
which is not preconnected. -/
theorem IsClosed.exists_not_isPreconnected_frontier_connectedComponentIn_compl (hs : IsClosed s)
    (htc : IsClosed t) (ht : IsPreconnected t) (hst : s ∪ t = univ)
    (hn : ¬ IsPreconnected (s ∩ t)) :
    ∃ x ∉ s, ¬ IsPreconnected (frontier (connectedComponentIn sᶜ x)) := by
  by_contra! hcon
  refine hn ((hs.inter htc).isPreconnected_iff_forall_disjoint.2 fun h k hh hk hhk hu ⟨p, hp⟩
    ⟨q, hq⟩ ↦ ?_)
  obtain ⟨hhs, hht⟩ := subset_inter_iff.1 (subset_union_left.trans hu.le)
  obtain ⟨hks, hkt⟩ := subset_inter_iff.1 (subset_union_right.trans hu.le)
  have hsct : sᶜ ⊆ t := compl_subset_iff_union.2 hst
  -- The frontier of a component of `sᶜ` lies in `s ∩ t`, so it lies in `h` or in `k`.
  obtain ⟨a, b, ha, hb, hab, hcov, hah, hbk⟩ := hh.exists_isClosed_sides hk hhs hks hhk fun x hx ↦
    (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_frontier).1 (hcon x hx) h k hh hk
      (hu.ge.trans' (subset_inter
        ((frontier_connectedComponentIn_compl_subset_frontier x).trans hs.frontier_subset)
        (frontier_subset_closure.trans
          (closure_minimal ((connectedComponentIn_subset _ _).trans hsct) htc)))) hhk
  have hha : h ⊆ a := hah.ge.trans inter_subset_left
  have hkb : k ⊆ b := hbk.ge.trans inter_subset_left
  -- So the preconnected set `t` is covered by the disjoint closed sets `a` and `b`, and meets both.
  obtain ⟨z, -, hza, hzb⟩ := isPreconnected_closed_iff.1 ht a b ha hb
    (fun z hz ↦ (em (z ∈ s)).elim (fun hzs ↦ union_subset_union hha hkb (hu.ge ⟨hzs, hz⟩))
      fun hzs ↦ hcov hzs)
    ⟨p, hht hp, hha hp⟩ ⟨q, hkt hq, hkb hq⟩
  exact disjoint_left.1 hab hza hzb
