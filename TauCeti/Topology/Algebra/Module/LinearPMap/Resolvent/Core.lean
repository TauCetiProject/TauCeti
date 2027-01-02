/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.LinearPMap.SmulSub
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Characterization
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Cores from a resolvent point

At a point `z` of the continuous resolvent set, the shift `z • I - A` identifies the graph of
a partial linear map `A` with its ambient space. A restriction to a submodule of the domain is
therefore a core precisely when its shifted range is dense.
-/

public section

open Set

namespace LinearPMap

variable {𝕜 X : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜] [AddCommGroup X] [Module 𝕜 X]
  [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X] [T2Space X]

/-- At a continuous resolvent point of `A`, graph density of a restriction is equivalent to
density of its shifted range. -/
theorem hasCore_iff_denseRange_smulSub {A : X →ₗ.[𝕜] X} {D : Submodule 𝕜 X}
    (hD : D ≤ A.domain) {z : 𝕜} (hz : z ∈ A.continuousResolventSet) :
    A.HasCore D ↔ DenseRange ((A.domRestrict D).smulSub z) := by
  obtain ⟨R, hR⟩ := mem_continuousResolventSet_iff.mp hz
  obtain ⟨hRight, hLeft⟩ := isResolventAt_iff_forall_mem_graph.mp hR
  let shift : X × X → X := fun p ↦ z • p.1 - p.2
  let lift : X → X × X := fun y ↦ (R y, z • R y - y)
  have hcShift : Continuous shift := (continuous_fst.const_smul z).sub continuous_snd
  have hcLift : Continuous lift :=
    R.continuous.prodMk ((R.continuous.const_smul z).sub continuous_id)
  have hShift : MapsTo shift ((A.domRestrict D).graph : Set (X × X))
      (range ((A.domRestrict D).smulSub z)) := by
    rintro p hp
    obtain ⟨x, rfl⟩ := (mem_graph_iff' _).1 hp
    exact ⟨x, smulSub_apply _ _ _⟩
  have hLift : MapsTo lift (range ((A.domRestrict D).smulSub z))
      ((A.domRestrict D).graph : Set (X × X)) := by
    rintro y ⟨x, rfl⟩
    have hx := (A.domRestrict D).mem_graph x
    have h := hLeft _ (le_graph_of_le domRestrict_le hx)
    dsimp only at h
    simpa only [SetLike.mem_coe, lift, smulSub_apply, h, sub_sub_cancel] using hx
  rw [hR.isClosed.hasCore_iff_graph_subset_closure hD]
  constructor
  · intro h y
    simpa only [shift, sub_sub_cancel] using hShift.closure hcShift (h (hRight y))
  · intro hd p hp
    have h := hLift.closure hcLift (hd (shift p))
    simpa only [lift, shift, hLeft p hp, sub_sub_cancel, Prod.mk.eta] using h

end LinearPMap
