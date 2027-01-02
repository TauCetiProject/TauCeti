/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Arc.Basic
import TauCeti.Topology.Arc.Separation
import TauCeti.Topology.Connected.PathConnected
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Frontier

/-!
# Finite frontiers where arcs are unique

In a locally path-connected Hausdorff space, remove `n` preconnected sets, for a natural number `n`,
and take a component of what remains. If any two distinct points of its frontier are the ends of
exactly one arc of the space, this frontier has at most `n` points: at most one in the closure of
each of the sets. So a neighbourhood with compact frontier in which any two distinct points are the
ends of exactly one arc of the space contains a connected open neighbourhood with finite frontier.
If the complement of the given point has `n` components, for a natural number `n`, this
neighbourhood can be chosen with at most `n` frontier points.

Local path-connectedness cannot be weakened to local connectedness. Let `K` be `[0, 1]^ℕ` with the
topology of the lexicographic order, a compact, connected, locally connected Hausdorff space that
contains no arc. The cone over `K` is a compact, connected, locally connected Hausdorff space, and
two distinct points of it are the ends of exactly one arc, which runs along the segments to the
apex. But the complement of the base is connected and has the whole base as its frontier, and every
open neighbourhood of the apex that is disjoint from the base has a frontier point on each of the
infinitely many segments.

## Main results

* `TauCeti.encard_frontier_connectedComponentIn_compl_iUnion_le_of_existsUnique`: the bound for the
  frontier of a component of the complement of a union of finitely many preconnected sets, in a
  locally path-connected Hausdorff space, if any two distinct points of the frontier are the ends of
  exactly one arc.
* `TauCeti.exists_isOpen_isConnected_finite_frontier_of_existsUnique`: in a locally path-connected
  Hausdorff space, a neighbourhood with compact frontier in which any two distinct points are the
  ends of exactly one arc of the space contains the closure of a connected open neighbourhood with
  finite frontier.
* `TauCeti.exists_isOpen_isConnected_encard_frontier_le_of_existsUnique`: under the same hypotheses,
  the neighbourhood contains the closure of a connected open neighbourhood of `x` for which the
  number of frontier points is at most the number of connected components of `{x}ᶜ`, both counted in
  `ℕ∞`. If `{x}ᶜ` has infinitely many components, this bound is vacuous, and the preceding theorem
  gives a finite frontier.

## References

* K. Kuratowski, *Topology*, Volume II, Academic Press and PWN, 1968, §51, VI, Theorems 4 and 6.
* S. B. Nadler, *Continuum Theory: An Introduction*, Dekker, 1992, 10.13 and 10.20.
-/

public section

open Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyPathConnectedSpace X] {w : Set X}
  {x : X}

/-- In a locally path-connected Hausdorff space, consider a component of the complement of the union
of finitely many preconnected sets `k i`. If any two distinct points of its frontier are the ends of
exactly one arc of the space, then the frontier has at most as many points as there are indices `i`.

The statement does not assume that `ι` is finite, but it has content only in this case: if `ι` is
infinite, then `ENat.card ι = ⊤` and the inequality holds automatically. -/
theorem encard_frontier_connectedComponentIn_compl_iUnion_le_of_existsUnique {ι : Type*}
    {k : ι → Set X} (hk : ∀ i, IsPreconnected (k i))
    (h : (frontier (connectedComponentIn (⋃ i, k i)ᶜ x)).Pairwise
      fun a b ↦ ∃! σ, IsArcBetween a b σ) :
    (frontier (connectedComponentIn (⋃ i, k i)ᶜ x)).encard ≤ ENat.card ι := by
  cases finite_or_infinite ι
  swap
  · simp
  set v := connectedComponentIn (⋃ i, k i)ᶜ x
  have hvk (i : ι) : Disjoint v (k i) :=
    disjoint_compl_left.mono (connectedComponentIn_subset _ _) (subset_iUnion k i)
  -- The closure of `v` meets the closure of each `k i` only in frontier points of `v`.
  have hvf (i : ι) : closure v ∩ closure (k i) ⊆ frontier v := by
    rw [frontier_eq_closure_inter_closure]
    exact inter_subset_inter_right _ (closure_mono (hvk i).subset_compl_left)
  have hsub (i : ι) : (closure v ∩ closure (k i)).Subsingleton :=
    isPreconnected_connectedComponentIn.subsingleton_closure_inter_closure_of_existsUnique
      (hk i) ((hvk i).inter_eq ▸ finite_empty) (h.mono (hvf i))
  have hfr : frontier v ⊆ ⋃ i, closure (k i) := by
    rw [← closure_iUnion_of_finite]
    exact (frontier_connectedComponentIn_compl_subset_frontier x).trans frontier_subset_closure
  choose f hf using fun y : frontier v ↦ mem_iUnion.1 (hfr y.property)
  rw [← ENat.card_coe_set_eq]
  exact ENat.card_le_card_of_injective (f := f) fun y z hyz ↦ Subtype.ext <| hsub (f y)
    ⟨frontier_subset_closure y.property, hf y⟩ ⟨frontier_subset_closure z.property, hyz ▸ hf z⟩

/-- In a locally path-connected Hausdorff space, let `w` be a neighbourhood of `x` with compact
frontier in which any two distinct points are the ends of exactly one arc of the space. Then `w`
contains the closure of a connected open neighbourhood of `x` with finite frontier. -/
theorem exists_isOpen_isConnected_finite_frontier_of_existsUnique (hw : w ∈ 𝓝 x)
    (hwc : IsCompact (frontier w)) (h : w.Pairwise fun a b ↦ ∃! σ, IsArcBetween a b σ) :
    ∃ v, IsOpen v ∧ IsConnected v ∧ x ∈ v ∧ closure v ⊆ w ∧ (frontier v).Finite := by
  have hxw : x ∉ frontier w := fun h ↦ h.2 (mem_interior_iff_mem_nhds.2 hw)
  obtain ⟨u, u', hu, hu', hwu, hxu', huu'⟩ := hwc.separation_of_notMem hxw
  -- The closures of the components of `u` do not contain `x`, and finitely many of them cover the
  -- frontier of `w`. Take the component `v` of `x` outside these.
  let k (y : X) : Set X := closure (connectedComponentIn u y)
  have hxk (y : X) : x ∉ k y :=
    ((huu'.mono_left (connectedComponentIn_subset u y)).closure_left hu').notMem_of_mem_right hxu'
  obtain ⟨t, -, ht⟩ := hwc.elim_nhds_subcover_nhdsSet (U := k) fun y hy ↦ Filter.mem_of_superset
    (connectedComponentIn_mem_nhds (hu.mem_nhds (hwu hy))) subset_closure
  rw [← iUnion_subtype (· ∈ t) (fun y ↦ k y), ← subset_interior_iff_mem_nhdsSet] at ht
  have hx : x ∈ (⋃ y : t, k y)ᶜ := by simp [hxk]
  set v := connectedComponentIn (⋃ y : t, k y)ᶜ x
  have hxv : x ∈ v := mem_connectedComponentIn hx
  have hvo : IsOpen v := (isClosed_iUnion_of_finite fun _ : t ↦
    isClosed_closure).isOpen_compl.connectedComponentIn
  have hvw : closure v ⊆ w :=
    isPreconnected_connectedComponentIn.closure.subset_of_disjoint_frontier
      (((disjoint_compl_left.mono (connectedComponentIn_subset _ _) interior_subset).closure_left
        isOpen_interior).mono_right ht) ⟨x, subset_closure hxv, mem_of_mem_nhds hw⟩
  refine ⟨v, hvo, isConnected_connectedComponentIn_iff.2 hx, hxv, hvw, encard_lt_top_iff.1 ?_⟩
  exact (encard_frontier_connectedComponentIn_compl_iUnion_le_of_existsUnique
    (fun _ : t ↦ isPreconnected_connectedComponentIn.closure)
    (h.mono (frontier_subset_closure.trans hvw))).trans_lt (by simp)

/-- In a locally path-connected Hausdorff space, let `w` be a neighbourhood of `x` with compact
frontier in which any two distinct points are the ends of exactly one arc of the space. Then `w`
contains the closure of a connected open neighbourhood of `x` for which the number of frontier
points is at most the number of connected components of `{x}ᶜ`, both counted in `ℕ∞`.

The bound has content only if `{x}ᶜ` has finitely many components: otherwise the right-hand side is
`⊤` and the inequality holds automatically. A neighbourhood with finite frontier exists in both
cases, by `TauCeti.exists_isOpen_isConnected_finite_frontier_of_existsUnique`. -/
theorem exists_isOpen_isConnected_encard_frontier_le_of_existsUnique (hw : w ∈ 𝓝 x)
    (hwc : IsCompact (frontier w)) (h : w.Pairwise fun a b ↦ ∃! σ, IsArcBetween a b σ) :
    ∃ v, IsOpen v ∧ IsConnected v ∧ x ∈ v ∧ closure v ⊆ w ∧
      (frontier v).encard ≤ ENat.card (ConnectedComponents ({x}ᶜ : Set X)) := by
  obtain ⟨u, huo, huc, hxu, huw, huf⟩ :=
    exists_isOpen_isConnected_finite_frontier_of_existsUnique hw hwc h
  cases finite_or_infinite (ConnectedComponents ({x}ᶜ : Set X))
  swap
  · exact ⟨u, huo, huc, hxu, huw, by simp⟩
  -- In each component of `{x}ᶜ`, join the points of the frontier of `u` by a compact set `k c`.
  have hc (c : ConnectedComponents ({x}ᶜ : Set X)) : IsPathConnected c.carrierIn :=
    (isOpen_compl_singleton.isOpen_carrierIn c).isConnected_iff_isPathConnected.1
      c.isConnected_carrierIn
  choose k hkc hkp hfk hkx using fun c ↦ (hc c).exists_isCompact_isPathConnected_between
    (huf.inter_of_left c.carrierIn) inter_subset_right
  have hxk : x ∈ (⋃ c, k c)ᶜ := by
    simpa using fun c hx ↦ c.carrierIn_subset (hkx c hx) rfl
  have hfu : frontier u ⊆ ⋃ c, k c := by
    have hux : frontier u ⊆ {x}ᶜ :=
      subset_compl_singleton_iff.2 ((disjoint_frontier_iff_isOpen.2 huo).notMem_of_mem_right hxu)
    intro y hy
    obtain ⟨c, hyc⟩ := mem_iUnion.1 (ConnectedComponents.iUnion_carrierIn.ge (hux hy))
    exact mem_iUnion.2 ⟨c, hfk c ⟨hy, hyc⟩⟩
  -- The component of `x` in the complement of these sets does not leave `u`.
  set v := connectedComponentIn (⋃ c, k c)ᶜ x
  have hvw : closure v ⊆ w :=
    (closure_mono (connectedComponentIn_subset_of_frontier_subset hxu hfu)).trans huw
  exact ⟨v, (isClosed_iUnion_of_finite fun c ↦ (hkc c).isClosed).isOpen_compl.connectedComponentIn,
    isConnected_connectedComponentIn_iff.2 hxk, mem_connectedComponentIn hxk, hvw,
    encard_frontier_connectedComponentIn_compl_iUnion_le_of_existsUnique
      (fun c ↦ (hkp c).isConnected.isPreconnected) (h.mono (frontier_subset_closure.trans hvw))⟩

end TauCeti
