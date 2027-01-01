/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Constructions.SumProd
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Decomposition of a subspace into ambient component carriers

When the connected-component quotient of a subspace is discrete, the subspace is homeomorphic
to the disjoint union of the components viewed as subsets of the ambient space.
-/

public noncomputable section

open Set Topology

namespace ConnectedComponents

variable {X : Type*} [TopologicalSpace X] {s : Set X}

/-- The ambient carrier of a component of a closed subspace is closed. -/
theorem _root_.IsClosed.isClosed_carrierIn (hs : IsClosed s) (C : ConnectedComponents s) :
    IsClosed C.carrierIn := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  rw [ConnectedComponents.carrierIn_mk]
  exact hs.connectedComponentIn

/-- Pulling the ambient carrier back into the subspace recovers the fibre of the component map. -/
theorem preimage_val_carrierIn (C : ConnectedComponents s) :
    (Subtype.val ⁻¹' C.carrierIn : Set s) = ConnectedComponents.mk ⁻¹' {C} := by
  rw [C.carrierIn_def, Subtype.val_injective.preimage_image]
  rfl

/-- The ambient carrier of a component of a compact subspace is compact. -/
instance instCompactSpaceCarrierIn [CompactSpace s] (C : ConnectedComponents s) :
    CompactSpace C.carrierIn := by
  rw [isCompact_iff_compactSpace.symm, C.carrierIn_def]
  exact ((isClosed_singleton (x := C)).preimage continuous_coe).isCompact.image
    continuous_subtypeVal

variable [DiscreteTopology (ConnectedComponents s)]

/-- In a subspace with discrete component quotient, each component inclusion is an open
embedding. -/
theorem isOpenEmbedding_inclusion_carrierIn (C : ConnectedComponents s) :
    IsOpenEmbedding (Set.inclusion C.carrierIn_subset : C.carrierIn → s) := by
  apply IsOpenEmbedding.inclusion
  rw [C.preimage_val_carrierIn]
  exact (isOpen_discrete {C}).preimage ConnectedComponents.continuous_coe

/-- A subspace with discrete component quotient is the disjoint union of its ambient component
carriers. -/
def sigmaCarrierInHomeomorph (s : Set X) [DiscreteTopology (ConnectedComponents s)] :
    (Σ C : ConnectedComponents s, C.carrierIn) ≃ₜ s := by
  let e (C : ConnectedComponents s) :
      (ConnectedComponents.mk ⁻¹' {C} : Set s) ≃ₜ C.carrierIn :=
    (Homeomorph.setCongr C.preimage_val_carrierIn.symm).trans
      (Homeomorph.Set.preimageVal C.carrierIn_subset)
  exact (Homeomorph.sigmaCongrRight fun C ↦ (e C).symm).trans
    TauCeti.connectedComponentsSigmaHomeomorph

/-- The decomposition homeomorphism is the component inclusion on each summand. -/
@[simp]
theorem sigmaCarrierInHomeomorph_apply (C : ConnectedComponents s) (x : C.carrierIn) :
    sigmaCarrierInHomeomorph s ⟨C, x⟩ = Set.inclusion C.carrierIn_subset x := by
  simp only [sigmaCarrierInHomeomorph, Homeomorph.trans_apply,
    Homeomorph.sigmaCongrRight_apply, TauCeti.connectedComponentsSigmaHomeomorph_apply,
    Homeomorph.symm_trans_apply, Homeomorph.Set.preimageVal_symm_apply,
    Homeomorph.setCongr_symm_apply]

/-- The inverse places a point in the summand indexed by its connected component. -/
@[simp]
theorem sigmaCarrierInHomeomorph_symm_apply (x : s) :
    (sigmaCarrierInHomeomorph s).symm x =
      ⟨ConnectedComponents.mk x, ⟨x, mem_carrierIn_iff.mpr ⟨x.property, rfl⟩⟩⟩ :=
  (sigmaCarrierInHomeomorph s).injective (by simp)

end ConnectedComponents
