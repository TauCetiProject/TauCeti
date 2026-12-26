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

An open embedding carries the interior of a set to the interior of its image. If the image is
closed, for instance if the set is compact and the target is Hausdorff, the same holds for the
frontier. In general the frontier of the image may be larger, since the range of the embedding need
not be closed.

## Main results

* `Topology.IsOpenEmbedding.interior_image`: `interior (f '' s) = f '' interior s`.
* `Topology.IsOpenEmbedding.frontier_image`: `frontier (f '' s) = f '' frontier s` if `f '' s` is
  closed.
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
  refine Subset.antisymm (fun y hy ↦ ?_) (hf.isOpenMap.image_interior_subset s)
  obtain ⟨x, -, rfl⟩ := interior_subset hy
  refine mem_image_of_mem f (interior_maximal ?_ (isOpen_interior.preimage hf.continuous) hy)
  exact fun z hz ↦ hf.injective.mem_set_image.1 (interior_subset hz)

/-- An open embedding carries the frontier of a set with closed image to the frontier of the
image. -/
theorem frontier_image (hf : IsOpenEmbedding f) (hs : IsClosed (f '' s)) :
    frontier (f '' s) = f '' frontier s := by
  have hs' : IsClosed s := hf.injective.preimage_image s ▸ hs.preimage hf.continuous
  rw [hs.frontier_eq, hs'.frontier_eq, hf.interior_image, image_sdiff hf.injective]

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
  rw [he.frontier_image ((isCompact_closedBall c r).image he.continuous).isClosed,
    frontier_closedBall _ hr]

end Topology.IsOpenEmbedding
