/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Topology.Homotopy.Path

/-!
# Locally contractible spaces are locally path-connected

Mathlib's `LocallyContractibleSpace` is the classical notion: every neighbourhood `U` of a point
contains a neighbourhood `V` whose inclusion into `U` is null-homotopic. Mathlib derives local
path-connectedness only from the stronger `StronglyLocallyContractibleSpace`. The classical notion
already suffices: the homotopy from the inclusion `V ↪ U` to a constant map joins every point of
`V` inside `U` to the same point, so `V` lies in the path component of `U` through the given point
(`LocallyContractibleSpace.locallyPathConnectedSpace`).

For the same reason the null-homotopy can be chosen to end at the given point `x`, and `V` can be
chosen open (`LocallyContractibleSpace.exists_isOpen_homotopic_const`).

Discrete spaces are strongly locally contractible, since singletons are open
(`TauCeti.instStronglyLocallyContractibleSpaceOfDiscreteTopology`).
-/

public section

open Topology

variable {X : Type*} [TopologicalSpace X]

/-- A discrete space is strongly locally contractible: its singletons are contractible and open. -/
instance (priority := 100) TauCeti.instStronglyLocallyContractibleSpaceOfDiscreteTopology
    [DiscreteTopology X] : StronglyLocallyContractibleSpace X :=
  .of_bases (p := fun _ _ ↦ True) (s := fun x (_ : Unit) ↦ {x})
    (fun x ↦ nhds_discrete X ▸ Filter.hasBasis_pure x) fun _ _ _ ↦ inferInstance

/-- In a locally contractible space, every neighbourhood `U` of `x` contains an open neighbourhood
`V` of `x` whose inclusion into `U` is homotopic to the constant map at `x`. -/
theorem LocallyContractibleSpace.exists_isOpen_homotopic_const (h : LocallyContractibleSpace X)
    {x : X} {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ hVU : V ⊆ U,
      (ContinuousMap.inclusion hVU).Homotopic (.const V ⟨x, mem_of_mem_nhds hU⟩) := by
  obtain ⟨W, hWU, hW, y, hy⟩ := h x U hU
  have hx : x ∈ interior W := mem_interior_iff_mem_nhds.2 hW
  have hV : (ContinuousMap.inclusion (interior_subset.trans hWU)).Homotopic
      (.const (interior W) y) :=
    hy.comp (.refl (ContinuousMap.inclusion (interior_subset : interior W ⊆ W)))
  have : Nonempty (interior W) := ⟨⟨x, hx⟩⟩
  refine ⟨interior W, isOpen_interior, hx, interior_subset.trans hWU, hV.trans ?_⟩
  obtain ⟨F⟩ := hV
  exact ContinuousMap.homotopic_const_iff.2 ⟨(F.evalAt ⟨x, hx⟩).symm⟩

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
