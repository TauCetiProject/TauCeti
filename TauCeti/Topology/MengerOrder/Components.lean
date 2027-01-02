/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Arc.Basic
public import TauCeti.Topology.MengerOrder.Basic
import TauCeti.Topology.Arc.Frontier
import TauCeti.Topology.Connected.Complement
import TauCeti.Topology.Connected.FiniteComponents

/-!
# The order of a point and the components of its complement

In a preconnected T₁ space, the complement of a point of order at most `n`, in the sense of
`TauCeti.HasMengerOrderLE`, has at most `n` connected components. In particular this holds in every
compact connected Hausdorff space. The components are counted by an extended natural number, so the
complement of a point that has order at most `n` for some `n` has finitely many components.

The converse fails in the circle: the complement of a point is connected, and no point has order at
most `1`. It holds for a point of a locally path-connected Hausdorff space that has a compact
neighbourhood in which any two distinct points are the ends of exactly one arc of the space.

The hypotheses of the first result are needed. A discrete space with three points is T₁, its points
have order at most `0`, and the complement of each of them has two components. Add to a discrete
space with two points a point whose only neighbourhood is the whole space: the new space is
connected, the new point has order at most `0`, and its complement has two components.

So are those of the converse. Each of the following spaces has a point that does not have order at
most `1`, although its complement is connected.

* The interval `[0, 1]` with its end `0` doubled is a locally path-connected T₁ space that is not
  Hausdorff. Let the point be one of the two copies of `0`. The subset `[0, 1 / 2]` with only this
  copy is a compact neighbourhood of it, and any two distinct points of this subset are the ends of
  exactly one arc.
* Attach to `[0, 1]` a segment of length `1` at each point `1 / k`, `k ≥ 1`, and take the length of
  the arc between two points as their distance. In this locally path-connected metric space any two
  distinct points are the ends of exactly one arc, and the point `0` has no compact neighbourhood.
* The apex of the cone described in `TauCeti.Topology.Arc.Frontier` is a point of a compact,
  connected, locally connected Hausdorff space that is not locally path-connected, and any two
  distinct points of this space are the ends of exactly one arc.

## Main results

* `TauCeti.HasMengerOrderLE.enatCard_connectedComponents_le`: in a preconnected T₁ space, the
  complement of a point of order at most `n` has at most `n` connected components.
* `TauCeti.hasMengerOrderLE_of_enatCard_connectedComponents_le`: in a locally path-connected
  Hausdorff space, a point whose complement has at most `n` components has order at most `n`, if any
  two distinct points of some compact neighbourhood of it are the ends of exactly one arc.

The equivalence for dendrites is in `TauCeti.Topology.Dendrite.MengerOrder`.

## References

* K. Kuratowski, *Topology*, Volume II, Academic Press and PWN, 1968, §51, VI, Theorem 6.
* S. B. Nadler, *Continuum Theory: An Introduction*, Dekker, 1992, 10.12 and 10.13.
* A. Illanes, *Continuum Theory*, Springer, 2025, 7.12.
-/

public section

open Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {x : X} {n : ℕ}

/-- **Order bounds the number of complementary components.** In a preconnected T₁ space, the
complement of a point of order at most `n` has at most `n` connected components. -/
theorem HasMengerOrderLE.enatCard_connectedComponents_le [PreconnectedSpace X] [T1Space X]
    (h : HasMengerOrderLE x n) : ENat.card (ConnectedComponents ({x}ᶜ : Set X)) ≤ n := by
  refine ENat.forall_natCast_le_iff_le.1 fun k hk ↦ ?_
  obtain ⟨U, hU, hUn, hUd⟩ := natCast_le_enatCard_connectedComponents_iff.1 hk
  -- Each clopen piece of `{x}ᶜ` is connected to the rest of the space through `x`.
  have hcard := h.enatCard_le (c := fun i ↦ {x} ∪ (↑) '' U i)
    (fun i ↦ isPreconnected_singleton.union_image_val_of_isClopen (hU i))
    (fun i ↦ subset_closure (.inl rfl))
    (fun i ↦ (hUn i).elim fun y hy ↦ ⟨y, .inr (mem_image_of_mem _ hy), y.property⟩)
    fun i j hij ↦ (union_inter_distrib_left _ _ _).ge.trans <| union_subset Subset.rfl <|
      (Set.disjoint_iff.1 <| (disjoint_image_iff Subtype.val_injective).2 (hUd hij)).trans
        (empty_subset _)
  simpa using hcard

/-- In a locally path-connected Hausdorff space, let `x` have a compact neighbourhood `w` in which
any two distinct points are the ends of exactly one arc of the space. If `{x}ᶜ` has at most `n`
connected components, then `x` has order at most `n`. -/
theorem hasMengerOrderLE_of_enatCard_connectedComponents_le [T2Space X]
    [LocallyPathConnectedSpace X] {w : Set X} (hw : w ∈ 𝓝 x) (hwc : IsCompact w)
    (h : w.Pairwise fun a b ↦ ∃! σ, IsArcBetween a b σ)
    (hn : ENat.card (ConnectedComponents ({x}ᶜ : Set X)) ≤ n) : HasMengerOrderLE x n := by
  refine hasMengerOrderLE_iff.2 fun w' hw' ↦ ?_
  obtain ⟨v, hvo, -, hxv, hvw, hv⟩ := exists_isOpen_isConnected_encard_frontier_le_of_existsUnique
    (Filter.inter_mem hw' hw) ((hwc.closure_of_subset inter_subset_right).of_isClosed_subset
      isClosed_frontier frontier_subset_closure) (h.inter_right w')
  exact ⟨v, subset_closure.trans (hvw.trans inter_subset_left), hvo, hxv, hv.trans hn⟩

end TauCeti
