/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Dendrite.Basic
import TauCeti.Topology.Arc.Frontier
import TauCeti.Topology.Arc.Separation

/-!
# Disjoint connected sets and finite frontiers in dendrites

In a dendrite, the closures of two disjoint preconnected sets have at most one common point. So a
component of the complement of a union of `n` preconnected sets, for a natural number `n`, has at
most `n` frontier points, and every point has arbitrarily small connected open neighbourhoods with
finite frontier. The number of points of these frontiers need not be bounded as the neighbourhoods
shrink: a dendrite can have a point that has order at most `n`, in the sense of
`TauCeti.HasMengerOrderLE`, for no `n`.

In the circle, a half-circle without its ends and the complementary closed half-circle are disjoint
and connected, and their closures have two common points.

## Main results

* `IsPreconnected.subsingleton_closure_inter_closure`: in a dendrite, the closures of two
  preconnected sets that have finitely many common points have at most one common point.
* `TauCeti.DendriteSpace.encard_frontier_connectedComponentIn_compl_iUnion_le`: in a dendrite, the
  frontier of a component of the complement of a union of finitely many preconnected sets has at
  most as many points as there are sets.
* `TauCeti.DendriteSpace.exists_isOpen_isConnected_finite_frontier`: every neighbourhood of a point
  of a dendrite contains a connected open neighbourhood of the point with finite frontier.

The corresponding results for locally path-connected Hausdorff spaces in which certain pairs of
points are the ends of exactly one arc are in `TauCeti.Topology.Arc.Separation` and
`TauCeti.Topology.Arc.Frontier`.

## References

* K. Kuratowski, *Topology*, Volume II, Academic Press and PWN, 1968, §51, VI, Theorem 4.
* S. B. Nadler, *Continuum Theory: An Introduction*, Dekker, 1992, 10.20.
-/

public section

open Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [DendriteSpace X] {s t w : Set X} {x : X}

/-- In a dendrite, let `s` and `t` be preconnected sets with finitely many common points, for
instance disjoint ones. Then the closures of `s` and `t` have at most one common point. In
particular, `closure s ∩ t` has at most one point. -/
theorem _root_.IsPreconnected.subsingleton_closure_inter_closure (hs : IsPreconnected s)
    (ht : IsPreconnected t) (hst : (s ∩ t).Finite) : (closure s ∩ closure t).Subsingleton :=
  hs.subsingleton_closure_inter_closure_of_existsUnique ht hst
    fun _ _ _ _ ↦ DendriteSpace.existsUnique_isArcBetween_iff.2

namespace DendriteSpace

/-- In a dendrite, the frontier of a component of the complement of the union of finitely many
preconnected sets `k i` has at most as many points as there are indices `i`.

The statement does not assume that `ι` is finite, but it has content only in this case: if `ι` is
infinite, then `ENat.card ι = ⊤` and the inequality holds automatically. -/
theorem encard_frontier_connectedComponentIn_compl_iUnion_le {ι : Type*} {k : ι → Set X}
    (hk : ∀ i, IsPreconnected (k i)) :
    (frontier (connectedComponentIn (⋃ i, k i)ᶜ x)).encard ≤ ENat.card ι :=
  encard_frontier_connectedComponentIn_compl_iUnion_le_of_existsUnique hk
    fun _ _ _ _ ↦ existsUnique_isArcBetween_iff.2

/-- **Small neighbourhoods with finite frontier.** In a dendrite, every neighbourhood of a point `x`
contains a connected open neighbourhood of `x` with finite frontier. -/
theorem exists_isOpen_isConnected_finite_frontier (hw : w ∈ 𝓝 x) :
    ∃ v ⊆ w, IsOpen v ∧ IsConnected v ∧ x ∈ v ∧ (frontier v).Finite := by
  obtain ⟨v, hvo, hvc, hxv, hvw, hv⟩ := exists_isOpen_isConnected_finite_frontier_of_existsUnique hw
    isClosed_frontier.isCompact fun _ _ _ _ ↦ existsUnique_isArcBetween_iff.2
  exact ⟨v, subset_closure.trans hvw, hvo, hvc, hxv, hv⟩

end DendriteSpace

end TauCeti
