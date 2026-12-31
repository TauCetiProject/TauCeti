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

The converse rests on a theorem on locally connected spaces, which does not use unicoherence
(`IsClosed.exists_not_isPreconnected_frontier_connectedComponentIn_compl`): if two closed sets `s`
and `t` cover the space, `t` is preconnected and `s ∩ t` is not, then some component of `sᶜ` has a
frontier that is not preconnected.

As in the definition of unicoherence, most statements are about preconnected sets. The component
`connectedComponentIn sᶜ x` is empty if `x ∈ s`.

## Main statements

* `IsPreconnected.frontier_of_compl`: in a unicoherent space, a preconnected set with preconnected
  complement has a preconnected frontier.
* `IsPreconnected.frontier_of_frontier_subset`: in a unicoherent space, a set `s` with preconnected
  closure has a preconnected frontier if the closure of some preconnected set that does not meet the
  interior of `s` contains the frontier of this interior. This includes disjoint preconnected sets
  with nested frontiers.
* `IsPreconnected.frontier_connectedComponentIn_compl`,
  `IsConnected.frontier_connectedComponentIn_compl`: in a unicoherent space, the components of the
  complement of a (pre)connected set have (pre)connected frontiers.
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

variable {X : Type*} [TopologicalSpace X] {s t : Set X}

/-! ### Frontiers in unicoherent spaces -/

section Unicoherent

variable [UnicoherentSpace X]

/-- In a unicoherent space, let `s` be a set with preconnected closure, and let `t` be a
preconnected set that does not meet the interior of `s` and whose closure contains the frontier of
this interior. Then the frontier of `s` is preconnected. This applies to disjoint preconnected sets
`s` and `t` with `frontier s ⊆ frontier t`. -/
theorem IsPreconnected.frontier_of_frontier_subset (hs : IsPreconnected (closure s))
    (ht : IsPreconnected t) (hst : Disjoint (interior s) t)
    (h : frontier (interior s) ⊆ closure t) : IsPreconnected (frontier s) := by
  have hsc : IsPreconnected (closure sᶜ) := by
    rw [closure_compl]
    exact ht.compl_of_frontier_subset_closure isOpen_interior hst h
  rw [frontier_eq_closure_inter_closure]
  exact hs.inter_of_union_eq_univ hsc isClosed_closure isClosed_closure
    (by rw [← closure_union, union_compl_self, closure_univ])

/-- In a unicoherent space, a preconnected set with preconnected complement has a preconnected
frontier. -/
theorem IsPreconnected.frontier_of_compl (hs : IsPreconnected s) (hsc : IsPreconnected sᶜ) :
    IsPreconnected (frontier s) :=
  hs.closure.frontier_of_frontier_subset hsc (disjoint_compl_right.mono_left interior_subset)
    (frontier_interior_subset.trans (frontier_compl s ▸ frontier_subset_closure))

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

/-! ### The converse of the frontier theorem -/

section LocallyConnected

variable [LocallyConnectedSpace X]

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
