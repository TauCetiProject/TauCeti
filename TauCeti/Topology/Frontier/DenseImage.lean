/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Continuous

/-!
# Frontiers of open images of dense sets

For a continuous injection `f` and a dense set `s` whose image is open, the frontier of `f '' s`
meets the range of `f` exactly in `f '' sᶜ`.
It equals that image if and only if the range is closed.

## Main results

* `Continuous.preimage_frontier_image_of_dense` identifies the preimage of the frontier with `sᶜ`.
* `Continuous.image_compl_eq_frontier_image_inter_range_of_dense` identifies the part of the
  frontier in the range with the image of the complement.
* `Continuous.frontier_image_eq_image_compl_iff_isClosed_range` characterizes when the whole
  frontier is the image of the complement.
-/

public section

open Set

namespace Continuous

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {s : Set X}

/-- If a continuous injection maps a dense set to an open set, the preimage of the frontier of
that image is the complement of the dense set. -/
theorem preimage_frontier_image_of_dense (hf : Continuous f) (hinj : Function.Injective f)
    (hs : Dense s) (ho : IsOpen (f '' s)) : f ⁻¹' frontier (f '' s) = sᶜ := by
  rw [ho.frontier_eq, preimage_sdiff,
    preimage_eq_univ_iff.2 (hf.range_subset_closure_image_dense hs), preimage_image_eq _ hinj,
    ← compl_eq_univ_sdiff]

/-- If a continuous injection maps a dense set to an open set, the image of its complement is
where the frontier of the open image meets the range. -/
theorem image_compl_eq_frontier_image_inter_range_of_dense (hf : Continuous f)
    (hinj : Function.Injective f) (hs : Dense s) (ho : IsOpen (f '' s)) :
    f '' sᶜ = frontier (f '' s) ∩ range f := by
  rw [← hf.preimage_frontier_image_of_dense hinj hs ho, image_preimage_eq_inter_range]

/-- If a continuous injection maps a dense set to an open set, the frontier of the open image
is the image of the complement exactly when the range is closed. -/
theorem frontier_image_eq_image_compl_iff_isClosed_range (hf : Continuous f)
    (hinj : Function.Injective f) (hs : Dense s) (ho : IsOpen (f '' s)) :
    frontier (f '' s) = f '' sᶜ ↔ IsClosed (range f) := by
  constructor
  · intro h
    simpa only [closure_eq_self_union_frontier, h, ← image_union, union_compl_self, image_univ]
      using (isClosed_closure : IsClosed (closure (f '' s)))
  · intro h
    rw [hf.image_compl_eq_frontier_image_inter_range_of_dense hinj hs ho,
      inter_eq_left.2 (frontier_subset_closure.trans
        (h.closure_subset_iff.2 (image_subset_range f s)))]

end Continuous
