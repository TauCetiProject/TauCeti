/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Closed embeddings of components of a restricted preimage

For a closed embedding into an ambient space, the connected components cut out by an
arbitrary target subset are closed embeddings into that subset. The domain can be written
as a connected component within a set in the original source.
-/

public section

open Set

namespace Topology.IsClosedEmbedding

/-- If `f` is a closed embedding, the component of `f ⁻¹' s` through `x` embeds as a closed
subspace of `s`. The induced map is proper by `IsClosedEmbedding.isProperMap`. -/
theorem connectedComponentIn_restrictPreimage {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsClosedEmbedding f)
    {s : Set Y} (x : X) :
    IsClosedEmbedding (fun y : connectedComponentIn (f ⁻¹' s) x ↦
      (⟨f y.val, connectedComponentIn_subset (f ⁻¹' s) x y.property⟩ : s)) := by
  let j : connectedComponentIn (f ⁻¹' s) x → f ⁻¹' s := fun y ↦
    ⟨y.val, connectedComponentIn_subset (f ⁻¹' s) x y.property⟩
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.codRestrict _ (fun y ↦
    connectedComponentIn_subset (f ⁻¹' s) x y.property)
  refine (hf.restrictPreimage s).comp ⟨hj, ?_⟩
  by_cases hx : x ∈ f ⁻¹' s
  · have hcomponent := connectedComponentIn_eq_image hx
    have hrange : range j = connectedComponent (⟨x, hx⟩ : f ⁻¹' s) := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        obtain ⟨w, hw, hwz⟩ := hcomponent.subset z.property
        have hwj : w = j z := Subtype.ext hwz
        exact hwj ▸ hw
      · intro hy
        exact ⟨⟨y.val, hcomponent.symm.subset ⟨y, hy, rfl⟩⟩, rfl⟩
    rw [hrange]
    exact isClosed_connectedComponent
  · have hrange : range j = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro _ ⟨y, rfl⟩
      exact (connectedComponentIn_eq_empty hx).subset y.property
    rw [hrange]
    exact isClosed_empty

end Topology.IsClosedEmbedding
