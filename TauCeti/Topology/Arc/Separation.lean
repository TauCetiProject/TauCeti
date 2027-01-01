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
`y`.

By `TauCeti.existsUnique_isArcBetween_iff` the results apply to any two distinct points that are
joined by a path in a locally path-connected Hausdorff space without Jordan curves.

Local path-connectedness cannot be weakened to local connectedness. Join the ends of `[0, 1]` to the
ends of the closed long ray `[0, ω₁]`. In this compact, connected, locally connected Hausdorff space
`[0, 1]` is the only arc between its ends, but it is not contained in the closed long ray, which is
connected and contains them, and no point separates them.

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

## References

* A. Illanes, *Continuum Theory*, Springer, 2025, 7.5 and 7.6.
-/

public section

open Set

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyPathConnectedSpace X] {σ s : Set X}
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

end TauCeti
