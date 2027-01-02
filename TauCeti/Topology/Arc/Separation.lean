/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Arc.Basic
public import TauCeti.Topology.Connected.Separates
import TauCeti.Topology.Connected.Arcwise

/-!
# Arcs and the points that separate their ends

Every preconnected set that contains two points `x` and `y` also contains the points `z` for which
`{z}` separates `x` from `y`. In particular these points lie on every arc from `x` to `y`. This file
shows that in a locally path-connected Hausdorff space they fill the arc, up to its ends, exactly if
it is the only arc from `x` to `y`. The arc is then the least preconnected set that contains `x` and
`y`. So preconnected sets behave well where arcs are unique: an intersection of them is preconnected
if any two distinct points of the intersection are the ends of exactly one arc of the space, and a
preconnected set with this property is locally path-connected.

By `TauCeti.existsUnique_isArcBetween_iff` the results apply to any two distinct points that are
joined by a path in a locally path-connected Hausdorff space without Jordan curves.

Local path-connectedness cannot be weakened to local connectedness. Join the ends of `[0, 1]` to the
ends of the closed long ray `[0, ω₁]`. In this compact, connected, locally connected Hausdorff space
`[0, 1]` is the only arc between its ends, but it is not contained in the closed long ray, which is
connected and contains them, and no point separates them. The two sets are connected and meet in
two points only. Any two distinct points of the closed long ray are the ends of exactly one arc of
the space, but the closed long ray is not locally path-connected.

The results on intersections and on local path-connectedness need the Hausdorff property. Add to a
space `Z` a point that lies in every nonempty open set, with `Z` as a closed subspace. The new space
is locally path-connected and has the same arcs as `Z`. For `Z = [0, 1]` the set `[0, 1]` and
the set of `0`, `1` and the new point are connected, and they meet in `{0, 1}`. If `Z` is the union
of the segments in the plane from `(0, 1)` to `(0, 0)` and to the points `(1 / n, 0)`, `n ≥ 1`, then
`Z` is connected and any two distinct points of it are the ends of exactly one arc, but it is not
locally connected.

## Main results

* `TauCeti.IsArcBetween.eq_setOf_separates_iff`: in a locally path-connected Hausdorff space, an arc
  consists of its ends and the points that separate them if and only if it is the only arc with
  these ends.
* `TauCeti.IsArcBetween.subset_of_isPreconnected_of_existsUnique`: in a locally path-connected
  Hausdorff space, an arc that is the only one with its ends lies in every preconnected set that
  contains them.
* `IsPreconnected.exists_isArcBetween_subset_of_existsUnique`: in a locally path-connected Hausdorff
  space, two points of a preconnected set that are the ends of exactly one arc are the ends of an
  arc in this set.
* `TauCeti.isPathConnected_sInter_of_existsUnique_isArcBetween`,
  `TauCeti.isPreconnected_sInter_of_existsUnique_isArcBetween`: in a locally path-connected
  Hausdorff space, an intersection of preconnected sets is preconnected, and path-connected if it is
  nonempty, provided that any two distinct points of it are the ends of exactly one arc.
* `IsPreconnected.locallyPathConnectedSpace_of_existsUnique`: in a locally path-connected Hausdorff
  space, a preconnected set is locally path-connected if any two distinct points of it are the ends
  of exactly one arc of the space.
* `IsPreconnected.subsingleton_closure_inter_closure_of_existsUnique`: in a locally path-connected
  Hausdorff space, let two preconnected sets have finitely many common points. If any two distinct
  common points of their closures are the ends of exactly one arc, then the closures have at most
  one common point.

## References

* A. Illanes, *Continuum Theory*, Springer, 2025, 7.5, 7.6 and Exercises 7.34 and 7.38.
* S. B. Nadler, *Continuum Theory: An Introduction*, Dekker, 1992, 10.6 and 10.10.
-/

public section

open Function Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyPathConnectedSpace X] {σ s t : Set X}
  {x y : X}

/-- **Arcs and separation.** In a locally path-connected Hausdorff space, an arc from `x` to `y`
consists of `x`, `y` and the points `z` for which `{z}` separates `x` from `y` if and only if it is
the only arc from `x` to `y`. -/
theorem IsArcBetween.eq_setOf_separates_iff (hσ : IsArcBetween x y σ) :
    σ = {z | z = x ∨ z = y ∨ ({z} : Set X).Separates x y} ↔ ∃! τ, IsArcBetween x y τ := by
  refine ⟨fun h ↦ ⟨σ, hσ, fun τ hτ ↦ ?_⟩, fun h ↦ Subset.antisymm (fun z hz ↦ ?_) <|
    hσ.isConnected.isPreconnected.setOf_separates_subset hσ.left_mem hσ.right_mem⟩
  · have hστ : σ ⊆ τ := h.trans_subset <|
      hτ.isConnected.isPreconnected.setOf_separates_subset hτ.left_mem hτ.right_mem
    exact (hτ.minimal_isPreconnected.eq_of_subset
      ⟨hσ.isConnected.isPreconnected, hσ.pair_subset⟩ hστ).symm
  · by_contra hxyz
    rw [mem_ofPred_eq, not_or, not_or] at hxyz
    obtain ⟨hzx, hzy, hsep⟩ := hxyz
    -- `z` does not separate `x` from `y`, so some arc from `x` to `y` avoids `z`
    rw [isClosed_singleton.separates_iff_not_joinedIn (Ne.symm hzx) (Ne.symm hzy), not_not] at hsep
    obtain ⟨γ, hγ, hγz⟩ := hsep.exists_injective_path hσ.ne
    exact hγz (h.unique hσ (isArcBetween_range hγ) ▸ hz) rfl

/-- In a locally path-connected Hausdorff space, an arc that is the only one from `x` to `y` lies in
every preconnected set that contains `x` and `y`. -/
theorem IsArcBetween.subset_of_isPreconnected_of_existsUnique (hσ : IsArcBetween x y σ)
    (h : ∃! τ, IsArcBetween x y τ) (hs : IsPreconnected s) (hx : x ∈ s) (hy : y ∈ s) : σ ⊆ s :=
  (hσ.eq_setOf_separates_iff.2 h).trans_subset (hs.setOf_separates_subset hx hy)

/-- In a locally path-connected Hausdorff space, two points of a preconnected set that are the ends
of exactly one arc are the ends of an arc in this set. -/
theorem _root_.IsPreconnected.exists_isArcBetween_subset_of_existsUnique (hs : IsPreconnected s)
    (hx : x ∈ s) (hy : y ∈ s) (h : ∃! τ, IsArcBetween x y τ) : ∃ σ ⊆ s, IsArcBetween x y σ :=
  h.exists.imp fun _ hσ ↦ ⟨hσ.subset_of_isPreconnected_of_existsUnique h hs hx hy, hσ⟩

/-- **Intersections of connected sets.** In a locally path-connected Hausdorff space, a nonempty
intersection of preconnected sets is path-connected if any two distinct points of it are the ends of
exactly one arc in the space. -/
theorem isPathConnected_sInter_of_existsUnique_isArcBetween {S : Set (Set X)}
    (hS : ∀ s ∈ S, IsPreconnected s) (hne : (⋂₀ S).Nonempty)
    (h : ∀ x ∈ ⋂₀ S, ∀ y ∈ ⋂₀ S, x ≠ y → ∃! τ, IsArcBetween x y τ) : IsPathConnected (⋂₀ S) := by
  refine isPathConnected_iff.2 ⟨hne, fun x hx y hy ↦ ?_⟩
  obtain rfl | hxy := eq_or_ne x y
  · exact JoinedIn.refl hx
  -- the only arc from `x` to `y` lies in every member of `S`
  obtain ⟨τ, hτ, -⟩ := h x hx y hy hxy
  have hτS : τ ⊆ ⋂₀ S := subset_sInter fun s hs ↦
    hτ.subset_of_isPreconnected_of_existsUnique (h x hx y hy hxy) (hS s hs) (hx s hs) (hy s hs)
  obtain ⟨γ, -, rfl⟩ := isArcBetween_iff.1 hτ
  exact ⟨γ, range_subset_iff.1 hτS⟩

/-- In a locally path-connected Hausdorff space, an intersection of preconnected sets is
preconnected if any two distinct points of it are the ends of exactly one arc in the space. -/
theorem isPreconnected_sInter_of_existsUnique_isArcBetween {S : Set (Set X)}
    (hS : ∀ s ∈ S, IsPreconnected s)
    (h : ∀ x ∈ ⋂₀ S, ∀ y ∈ ⋂₀ S, x ≠ y → ∃! τ, IsArcBetween x y τ) : IsPreconnected (⋂₀ S) := by
  obtain hS₀ | hne := (⋂₀ S).eq_empty_or_nonempty
  · exact hS₀ ▸ isPreconnected_empty
  · exact (isPathConnected_sInter_of_existsUnique_isArcBetween hS hne h).isConnected.isPreconnected

/-- In a locally path-connected Hausdorff space, a preconnected set is locally path-connected if any
two distinct points of it are the ends of exactly one arc in the space. -/
theorem _root_.IsPreconnected.locallyPathConnectedSpace_of_existsUnique (hs : IsPreconnected s)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃! τ, IsArcBetween x y τ) : LocallyPathConnectedSpace s := by
  -- path-connected neighbourhoods in the space meet `s` in path-connected sets
  refine .of_bases (fun x ↦ IsInducing.subtypeVal.basis_nhds (path_connected_basis (x : X)))
    fun x v ⟨hv, hvc⟩ ↦ ?_
  have hvs := isPathConnected_sInter_of_existsUnique_isArcBetween (S := {s, v})
    (by simp [hs, hvc.isConnected.isPreconnected]) ⟨x, by simp [mem_of_mem_nhds hv]⟩
    fun y hy z hz ↦ h y (hy s (by simp)) z (hz s (by simp))
  rw [sInter_pair] at hvs
  simpa using hvs.preimage_coe inter_subset_left

/-- In a locally path-connected Hausdorff space, let `s` and `t` be preconnected sets with finitely
many common points, for instance disjoint ones. If any two distinct common points of the closures of
`s` and `t` are the ends of exactly one arc, then the closures have at most one common point. -/
theorem _root_.IsPreconnected.subsingleton_closure_inter_closure_of_existsUnique
    (hs : IsPreconnected s) (ht : IsPreconnected t) (hst : (s ∩ t).Finite)
    (h : (closure s ∩ closure t).Pairwise fun a b ↦ ∃! σ, IsArcBetween a b σ) :
    (closure s ∩ closure t).Subsingleton := by
  intro a ha b hb
  by_contra hab
  obtain ⟨σ, hσ⟩ := (h ha hb hab).exists
  -- The arc from `a` to `b` lies in `s` and in `t`, up to its ends, but it is infinite.
  have hsub {r : Set X} (hr : IsPreconnected r) (har : a ∈ closure r) (hbr : b ∈ closure r) :
      σ ⊆ {a, b} ∪ r :=
    hσ.subset_of_isPreconnected_of_existsUnique (h ha hb hab)
      (hr.subset_closure subset_union_right (union_subset (pair_subset har hbr) subset_closure))
      (by simp) (by simp)
  refine hσ.infinite (((toFinite {a, b}).union hst).subset ?_)
  rw [union_inter_distrib_left]
  exact subset_inter (hsub hs ha.1 hb.1) (hsub ht ha.2 hb.2)

end TauCeti
