/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Topology.Homotopy.Path

/-!
# Locally contractible spaces

Mathlib's `LocallyContractibleSpace` is the classical notion: every neighbourhood `U` of a point
contains a neighbourhood `V` whose inclusion into `U` is null-homotopic. Mathlib derives local
path-connectedness only from the stronger `StronglyLocallyContractibleSpace`. The classical notion
already suffices: the homotopy from the inclusion `V ↪ U` to a constant map joins every point of
`V` inside `U` to the same point, so `V` lies in the path component of `U` through the given point
(`LocallyContractibleSpace.locallyPathConnectedSpace`).

Strong local contractibility is a local property: a space covered by the images of open embeddings
of strongly locally contractible spaces is strongly locally contractible
(`StronglyLocallyContractibleSpace.of_exists_isOpenEmbedding`).
-/

public section

open Topology

variable {X : Type*} [TopologicalSpace X]

/-- A locally contractible space, in the classical sense that every neighbourhood of a point
contains a neighbourhood whose inclusion is null-homotopic, is locally path-connected. -/
theorem LocallyContractibleSpace.locallyPathConnectedSpace (h : LocallyContractibleSpace X) :
    LocallyPathConnectedSpace X := by
  refine locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.mpr fun x u _ hxu => ?_
  obtain ⟨V, hVu, hV, y, ⟨F⟩⟩ := h x u (‹IsOpen u›.mem_nhds hxu)
  -- Each point of `V` is joined inside `u` to the centre `y` of the null-homotopy.
  have hjoin : ∀ v ∈ V, JoinedIn u v y := fun v hv =>
    ⟨(F.evalAt ⟨v, hv⟩).map continuous_subtypeVal, fun t => (F (t, ⟨v, hv⟩)).property⟩
  refine Filter.mem_of_superset hV fun v hv => ?_
  exact (hjoin x (mem_of_mem_nhds hV)).trans (hjoin v hv).symm

/-- A space is strongly locally contractible if every point lies in the image of an open embedding
of a strongly locally contractible space. The space may depend on the point. -/
theorem StronglyLocallyContractibleSpace.of_exists_isOpenEmbedding
    (h : ∀ x : X, ∃ (Y : Type*) (_ : TopologicalSpace Y) (_ : StronglyLocallyContractibleSpace Y)
      (j : Y → X), IsOpenEmbedding j ∧ x ∈ Set.range j) :
    StronglyLocallyContractibleSpace X where
  contractible_basis x := by
    rw [Filter.hasBasis_self]
    intro t ht
    obtain ⟨Y, _, _, j, hj, y, rfl⟩ := h x
    obtain ⟨s, ⟨hs, hsc⟩, hst⟩ :=
      (contractible_basis y).mem_iff.mp (hj.continuous.continuousAt.preimage_mem_nhds ht)
    exact ⟨j '' s, hj.isOpenMap.image_mem_nhds hs,
      (hj.isEmbedding.homeomorphImage s).contractibleSpace_iff.mp hsc,
      Set.image_subset_iff.mpr hst⟩
