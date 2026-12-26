/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Interiors and frontiers of images under open embeddings

An open embedding carries the interior of a set to the interior of its image, and the frontier of
the set to the part of the frontier of the image that lies in the range of the embedding. The
frontier of the image may be larger, since the range need not be closed. It is not if the range
contains the closure of the image, for instance if the set is compact and the target is Hausdorff.

## Main results

* `Topology.IsOpenEmbedding.interior_image`: `interior (f '' s) = f '' interior s`.
* `Topology.IsOpenEmbedding.frontier_image_inter_range`:
  `frontier (f '' s) ∩ range f = f '' frontier s`.
* `Topology.IsOpenEmbedding.frontier_image`: `frontier (f '' s) = f '' frontier s` if the closure of
  `f '' s` lies in the range of `f`.
* `Topology.IsOpenEmbedding.interior_image_closedBall`,
  `Topology.IsOpenEmbedding.frontier_image_closedBall`: the images of closed balls.
-/

public section

open Metric Set Topology

namespace Topology.IsOpenEmbedding

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {s : Set X}

/-- An open embedding carries interiors to interiors. -/
theorem interior_image (hf : IsOpenEmbedding f) (s : Set X) :
    interior (f '' s) = f '' interior s := by
  rw [← image_preimage_eq_of_subset (interior_subset.trans (image_subset_range f s)),
    hf.isOpenMap.preimage_interior_eq_interior_preimage hf.continuous,
    preimage_image_eq _ hf.injective]

/-- An open embedding carries the frontier of a set to the part of the frontier of the image that
lies in the range of the embedding. -/
theorem frontier_image_inter_range (hf : IsOpenEmbedding f) (s : Set X) :
    frontier (f '' s) ∩ range f = f '' frontier s := by
  rw [← image_preimage_eq_inter_range,
    hf.isOpenMap.preimage_frontier_eq_frontier_preimage hf.continuous,
    preimage_image_eq _ hf.injective]

/-- An open embedding carries the frontier of a set to the frontier of the image if its range
contains the closure of the image, for instance if the image is closed. -/
theorem frontier_image (hf : IsOpenEmbedding f) (hs : closure (f '' s) ⊆ range f) :
    frontier (f '' s) = f '' frontier s := by
  rw [← hf.frontier_image_inter_range, inter_eq_left.2 (frontier_subset_closure.trans hs)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e : E → Y}

/-- An open embedding of a real normed space carries the open ball to the interior of the image of
the closed ball. -/
theorem interior_image_closedBall (he : IsOpenEmbedding e) (c : E) {r : ℝ} (hr : r ≠ 0) :
    interior (e '' closedBall c r) = e '' ball c r := by
  rw [he.interior_image, interior_closedBall _ hr]

/-- An open embedding of a finite-dimensional real normed space into a Hausdorff space carries the
sphere to the frontier of the image of the closed ball. -/
theorem frontier_image_closedBall [ProperSpace E] [T2Space Y] (he : IsOpenEmbedding e) (c : E)
    {r : ℝ} (hr : r ≠ 0) : frontier (e '' closedBall c r) = e '' sphere c r := by
  have hc : IsClosed (e '' closedBall c r) :=
    ((isCompact_closedBall c r).image he.continuous).isClosed
  rw [he.frontier_image (hc.closure_eq.trans_subset (image_subset_range _ _)),
    frontier_closedBall _ hr]

end Topology.IsOpenEmbedding
