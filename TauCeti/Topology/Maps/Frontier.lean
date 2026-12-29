/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Separation.Hausdorff

/-!
# Frontiers of images

If `f` commutes with closure on `s` and sends `interior s` into `interior (f '' s)`, the frontier
of `f '' s` equals `f '' frontier s` exactly when that image of the frontier is disjoint from
`interior (f '' s)`. Openness of `f` supplies the interior inclusion. Compactness of `closure s`
and continuity on it supply the closure equality in a Hausdorff codomain.

This criterion applies to the projection of one relatively compact lifted cell of a geodesic
filling under an open covering map when the boundary of the cell maps outside the cell image.

## Main results

* `TauCeti.frontier_image_eq_image_frontier_iff` gives the criterion under closure equality.
* `TauCeti.frontier_image_eq_image_frontier_iff_of_isCompact_closure` gives the compact-closure
  criterion for a map continuous on the closure.

## References

The covering application is adapted from `shuxuezhuyi/lean-low-dimensional-topology`.
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
[Public source](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Hyperbolic/FillingCellBoundary.lean#L23-L39)
[License](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE)
-/

public section

open Set Topology

namespace TauCeti

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
  {s : Set X}

/-- If `f` commutes with closure on `s` and sends its interior into the interior of its image,
then `f` commutes with frontier on `s` exactly when the image of the frontier avoids the
interior of the image. -/
theorem frontier_image_eq_image_frontier_iff (hclosure : closure (f '' s) = f '' closure s)
    (hinterior : f '' interior s ⊆ interior (f '' s)) :
    frontier (f '' s) = f '' frontier s ↔ Disjoint (f '' frontier s) (interior (f '' s)) := by
  constructor
  · intro h
    rw [← h]
    exact disjoint_interior_frontier.symm
  · intro h
    refine Subset.antisymm ?_ ?_
    · simpa only [closure_sdiff_interior] using
        (sdiff_subset_sdiff hclosure.le hinterior).trans (subset_image_sdiff f _ _)
    · rw [← closure_sdiff_interior (f '' s), subset_sdiff]
      exact ⟨(image_mono frontier_subset_closure).trans hclosure.ge, h⟩

/-- For a map into a Hausdorff space, continuous on the compact closure of `s` and sending the
interior of `s` into the interior of its image, the frontier of the image is the image of the
frontier exactly when the image of the frontier avoids the interior of the image. -/
theorem frontier_image_eq_image_frontier_iff_of_isCompact_closure [T2Space Y]
    (hs : IsCompact (closure s)) (hf : ContinuousOn f (closure s))
    (hinterior : f '' interior s ⊆ interior (f '' s)) :
    frontier (f '' s) = f '' frontier s ↔ Disjoint (f '' frontier s) (interior (f '' s)) :=
  frontier_image_eq_image_frontier_iff (image_closure_of_isCompact hs hf).symm hinterior

end TauCeti
