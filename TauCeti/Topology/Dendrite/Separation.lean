/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Connected.Separates
public import TauCeti.Topology.Dendrite.Basic
import TauCeti.Topology.Arc.Separation

/-!
# Arcs in dendrites and separation

In a dendrite, the arc between two distinct points `x` and `y` can be described without paths: it
consists of `x`, `y` and the points `z` for which `{z}` separates `x` from `y`. So it lies in every
preconnected set that contains `x` and `y`, and every connected subset of a dendrite is arcwise
connected.

The description of arcs by separating points fails in the circle, where no point separates two
others, although connected subsets of the circle are arcwise connected as well.

## Main results

* `TauCeti.IsArcBetween.eq_setOf_separates`: an arc in a dendrite consists of its ends and the
  points that separate them.
* `TauCeti.IsArcBetween.subset_of_isPreconnected`: a preconnected subset of a dendrite contains
  every arc between two of its points.
* `IsPreconnected.exists_isArcBetween_subset`: two distinct points of a preconnected subset of a
  dendrite are the ends of an arc in this subset.

The corresponding results for a pair of points that are the ends of exactly one arc, in a locally
path-connected Hausdorff space, are in `TauCeti.Topology.Arc.Separation`.

## References

* A. Illanes, *Continuum Theory*, Springer, 2025, 7.5 and 7.6.
* S. B. Nadler, *Continuum Theory: An Introduction*, Dekker, 1992, 10.9.
-/

public section

open Set

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [DendriteSpace X] {σ s : Set X} {x y : X}

/-- **Arcs and separation in dendrites.** In a dendrite, an arc from `x` to `y` consists of `x`, `y`
and the points `z` for which `{z}` separates `x` from `y`. -/
theorem IsArcBetween.eq_setOf_separates (hσ : IsArcBetween x y σ) :
    σ = {z | z = x ∨ z = y ∨ ({z} : Set X).Separates x y} :=
  hσ.eq_setOf_separates_iff.2 (DendriteSpace.existsUnique_isArcBetween_iff.2 hσ.ne)

/-- In a dendrite, a preconnected set that contains `x` and `y` contains every arc from `x` to
`y`. -/
theorem IsArcBetween.subset_of_isPreconnected (hσ : IsArcBetween x y σ) (hs : IsPreconnected s)
    (hx : x ∈ s) (hy : y ∈ s) : σ ⊆ s :=
  hσ.subset_of_isPreconnected_of_existsUnique
    (DendriteSpace.existsUnique_isArcBetween_iff.2 hσ.ne) hs hx hy

/-- **Connected subsets of a dendrite are arcwise connected**: two distinct points of a preconnected
subset are the ends of an arc in this subset. -/
theorem _root_.IsPreconnected.exists_isArcBetween_subset (hs : IsPreconnected s) (hx : x ∈ s)
    (hy : y ∈ s) (hxy : x ≠ y) : ∃ σ ⊆ s, IsArcBetween x y σ :=
  hs.exists_isArcBetween_subset_of_existsUnique hx hy
    (DendriteSpace.existsUnique_isArcBetween_iff.2 hxy)

end TauCeti
