/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Separation.Hausdorff

/-!
# Interiors and frontiers of images under open embeddings

An open embedding carries the interior of a set to the interior of its image. If the target is
Hausdorff and the set is compact, the same holds for the frontier. For a set that is not compact the
frontier of the image may be larger, since the range of the embedding need not be closed.

## Main results

* `Topology.IsOpenEmbedding.interior_image`: `interior (f '' s) = f '' interior s`.
* `Topology.IsOpenEmbedding.frontier_image`: `frontier (f '' s) = f '' frontier s` for compact `s`.
-/

public section

open Set Topology

namespace Topology.IsOpenEmbedding

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {s : Set X}

/-- An open embedding carries interiors to interiors. -/
theorem interior_image (hf : IsOpenEmbedding f) (s : Set X) :
    interior (f '' s) = f '' interior s := by
  refine Subset.antisymm (fun y hy ↦ ?_) (hf.isOpenMap.image_interior_subset s)
  obtain ⟨x, -, rfl⟩ := interior_subset hy
  refine mem_image_of_mem f (interior_maximal ?_ (isOpen_interior.preimage hf.continuous) hy)
  exact fun z hz ↦ hf.injective.mem_set_image.1 (interior_subset hz)

/-- An open embedding into a Hausdorff space carries the frontier of a compact set to the frontier
of its image. -/
theorem frontier_image [T2Space Y] (hf : IsOpenEmbedding f) (hs : IsCompact s) :
    frontier (f '' s) = f '' frontier s := by
  have : T2Space X := hf.isEmbedding.t2Space
  rw [(hs.image hf.continuous).isClosed.frontier_eq, hs.isClosed.frontier_eq, hf.interior_image,
    image_sdiff hf.injective]

end Topology.IsOpenEmbedding
