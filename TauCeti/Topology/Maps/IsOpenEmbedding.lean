/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Maps.Basic

/-!
# Open embeddings: interiors and frontiers of images, and extension of continuous functions

An open embedding carries the interior of a set to the interior of its image, and the frontier of
the set to the part of the frontier of the image that lies in the range of the embedding. The
frontier of the image may be larger, since the range need not be closed. It is not if the range
contains the closure of the image, for instance if the set is compact and the target is Hausdorff.

If the range of an open embedding is closed, a continuous function on the source can be extended by
any continuous function on the target.

## Main results

* `Topology.IsOpenEmbedding.interior_image`: `interior (f '' s) = f '' interior s`.
* `Topology.IsOpenEmbedding.frontier_image_inter_range`:
  `frontier (f '' s) ∩ range f = f '' frontier s`.
* `Topology.IsOpenEmbedding.frontier_image`: `frontier (f '' s) = f '' frontier s` if the closure of
  `f '' s` lies in the range of `f`.
* `Topology.IsOpenEmbedding.continuous_extend`: `Function.extend f g h` is continuous if `g` and `h`
  are and the range of `f` is closed.
-/

public section

open Set Topology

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

/-- Let `f : X → Y` be an open embedding with closed range, for instance the inclusion of a clopen
subset. Then the function that is `g` on `X` and `h` outside `X` is continuous if `g` and `h`
are. -/
theorem continuous_extend {Z : Type*} [TopologicalSpace Z] (hf : IsOpenEmbedding f)
    (hr : IsClosed (range f)) {g : X → Z} {h : Y → Z} (hg : Continuous g) (hh : Continuous h) :
    Continuous (Function.extend f g h) := by
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  by_cases hy : y ∈ range f
  · obtain ⟨x, rfl⟩ := hy
    rw [← hf.continuousAt_iff, Function.extend_comp hf.injective]
    exact hg.continuousAt
  · refine hh.continuousAt.congr ?_
    filter_upwards [hr.isOpen_compl.mem_nhds hy] with x hx
    exact (Function.extend_apply' g h x hx).symm

end Topology.IsOpenEmbedding
