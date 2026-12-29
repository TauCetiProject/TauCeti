/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Separation.Hausdorff

/-!
# Families that leave every compact set

Let `f : X → Y` be a continuous map into a Hausdorff space. If the images `f (g i)` of a family of
points of `X` converge to a point of `Y` that is not in the range of `f`, then the `g i` leave every
compact subset of `X` (`Continuous.tendsto_cocompact_of_tendsto_comp`). For the inclusion of a
subspace, this says that a family of points of the subspace converging to a point outside it leaves
every compact subset of the subspace.
-/

public section

open Filter Set Topology

/-- **A family whose image converges outside the range leaves every compact set.** Let `f : X → Y`
be a continuous map into a Hausdorff space, and let `g` be a family of points of `X` such that
`f ∘ g` converges to a point that is not in the range of `f`. Then `g` tends to the cocompact filter
of `X`. -/
theorem Continuous.tendsto_cocompact_of_tendsto_comp {X Y ι : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f) {g : ι → X} {l : Filter ι}
    {y : Y} (hy : y ∉ range f) (h : Tendsto (f ∘ g) l (𝓝 y)) : Tendsto g l (cocompact X) := by
  refine hasBasis_cocompact.tendsto_right_iff.2 fun K hK ↦ ?_
  have hyK : y ∉ f '' K := fun hyK ↦ hy (image_subset_range f K hyK)
  filter_upwards [h ((hK.image hf).isClosed.isOpen_compl.mem_nhds hyK)] with i hi hiK
  exact hi (mem_image_of_mem f hiK)
