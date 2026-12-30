/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Paulo Duarte
-/
module

public import TauCeti.Topology.Connected.Unicoherent.Basic
import TauCeti.Topology.Connected.Complement
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Frontier.LocallyConnected

/-!
# Connected frontiers in unicoherent spaces

In a unicoherent space, a connected set with connected complement has a connected frontier. Hence
so does every component of the complement of a connected set: each hole of a connected set has a
connected boundary. On the circle this fails, since the complement of a closed arc with distinct end
points is an open arc, whose frontier has two points. For connected, locally connected spaces this
property characterises unicoherence.

The converse rests on a construction in locally connected spaces, which does not use unicoherence.
Suppose that every component of the complement of a set `s` has its frontier in one of two disjoint
closed subsets `h`, `k` of `s`. Then the components fall into two classes, and each class, together
with `h` or with `k`, is closed.

As in the definition of unicoherence, most statements are about preconnected sets. The component
`connectedComponentIn sᶜ x` is empty if `x ∈ s`.

## Main statements

* `IsPreconnected.frontier_of_compl`: in a unicoherent space, a preconnected set with preconnected
  complement has a preconnected frontier.
* `IsPreconnected.frontier_connectedComponentIn_compl`,
  `IsConnected.frontier_connectedComponentIn_compl`: in a unicoherent space, the components of the
  complement of a (pre)connected set have (pre)connected frontiers.
* `IsClosed.exists_isClosed_sides`: the two classes of components described above.
* `IsClosed.exists_not_isPreconnected_frontier_connectedComponentIn_compl`: in a locally connected
  space, if two closed sets `s` and `t` cover the space, `t` is preconnected and `s ∩ t` is not,
  then some component of `sᶜ` has a frontier that is not preconnected.
* `TauCeti.UnicoherentSpace.of_forall_isPreconnected_frontier`,
  `TauCeti.unicoherentSpace_iff_forall_isPreconnected_frontier`: a connected, locally connected
  space is unicoherent if and only if all components of complements of closed preconnected sets have
  preconnected frontiers.
* `IsClosed.exists_not_isPreconnected_compl_connectedComponentIn`: in a unicoherent, locally
  connected space, if the complement of an open set is not preconnected, then neither is the
  complement of one of its components.

## References

* K. Kuratowski, _Topology_, Volume II, Academic Press, 1968, §57, II, Theorem 6
* A. H. Stone, _Incidence relations in unicoherent spaces_, Trans. Amer. Math. Soc. 65 (1949),
  427–447, Theorem 1

## Tags

unicoherent, connected, frontier, connected component, locally connected
-/

public section

open Set TauCeti

variable {X : Type*} [TopologicalSpace X] {s t h k : Set X}

/-! ### Frontiers in unicoherent spaces -/

section Unicoherent

variable [UnicoherentSpace X]

/-- In a unicoherent space, a preconnected set with preconnected complement has a preconnected
frontier. -/
theorem IsPreconnected.frontier_of_compl (hs : IsPreconnected s) (hsc : IsPreconnected sᶜ) :
    IsPreconnected (frontier s) := by
  rw [frontier_eq_closure_inter_closure]
  exact hs.closure.inter_of_union_eq_univ hsc.closure isClosed_closure isClosed_closure
    (by rw [← closure_union, union_compl_self, closure_univ])

/-- In a unicoherent space, every connected component of the complement of a preconnected set has a
preconnected frontier. -/
theorem IsPreconnected.frontier_connectedComponentIn_compl (hs : IsPreconnected s) (x : X) :
    IsPreconnected (frontier (_root_.connectedComponentIn sᶜ x)) :=
  isPreconnected_connectedComponentIn.frontier_of_compl (hs.compl_connectedComponentIn_compl x)

/-- In a unicoherent space, the connected component of a point outside a connected set `s` in the
complement of `s` has a connected frontier. -/
theorem IsConnected.frontier_connectedComponentIn_compl (hs : IsConnected s) {x : X} (hx : x ∉ s) :
    IsConnected (frontier (connectedComponentIn sᶜ x)) :=
  ⟨nonempty_frontier_connectedComponentIn_compl hs.nonempty hx,
    hs.isPreconnected.frontier_connectedComponentIn_compl x⟩

end Unicoherent

/-! ### The two sides of a closed set -/

section LocallyConnected

variable [LocallyConnectedSpace X]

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

/-! ### The converse of the frontier theorem -/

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

namespace TauCeti

/-- **Converse of the frontier theorem.** A connected, locally connected space in which every
connected component of the complement of a closed preconnected set has a preconnected frontier is
unicoherent. -/
theorem UnicoherentSpace.of_forall_isPreconnected_frontier [ConnectedSpace X]
    (H : ∀ s : Set X, IsClosed s → IsPreconnected s → ∀ x ∉ s,
      IsPreconnected (frontier (connectedComponentIn sᶜ x))) : UnicoherentSpace X where
  isPreconnected_inter s t hsc htc hs ht hst := by
    by_contra hn
    obtain ⟨x, hx, hfr⟩ :=
      hsc.exists_not_isPreconnected_frontier_connectedComponentIn_compl htc ht hst hn
    exact hfr (H s hsc hs x hx)

/-- A connected, locally connected space is unicoherent if and only if every connected component of
the complement of a closed preconnected set has a preconnected frontier. -/
theorem unicoherentSpace_iff_forall_isPreconnected_frontier [ConnectedSpace X] :
    UnicoherentSpace X ↔ ∀ s : Set X, IsClosed s → IsPreconnected s → ∀ x,
      IsPreconnected (frontier (connectedComponentIn sᶜ x)) :=
  ⟨fun _ _ _ hs x ↦ hs.frontier_connectedComponentIn_compl x,
    fun H ↦ .of_forall_isPreconnected_frontier fun s hsc hs x _ ↦ H s hsc hs x⟩

end TauCeti

/-! ### Complements of open sets -/

/-- In a unicoherent, locally connected space, if a closed set `s` is not preconnected, then the
complement of some connected component of `sᶜ` is not preconnected. -/
theorem IsClosed.exists_not_isPreconnected_compl_connectedComponentIn [UnicoherentSpace X]
    (hs : IsClosed s) (hn : ¬ IsPreconnected s) :
    ∃ x ∉ s, ¬ IsPreconnected (connectedComponentIn sᶜ x)ᶜ := by
  obtain ⟨x, hx, hfr⟩ := hs.exists_not_isPreconnected_frontier_connectedComponentIn_compl
    isClosed_univ isPreconnected_univ (union_univ s) (by rwa [inter_univ])
  exact ⟨x, hx, fun hc ↦ hfr (isPreconnected_connectedComponentIn.frontier_of_compl hc)⟩

end LocallyConnected
