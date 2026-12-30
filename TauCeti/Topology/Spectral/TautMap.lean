/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Spectral.Taut
public import TauCeti.Topology.Spectral.LocallySpectral

/-!
# Taut maps

A locally spectral map is taut if the preimage of every taut open subspace is taut.
The condition applies to open subspaces even when they are not quasi-compact.

## Main results

* `TauCeti.isTautMap_id`: the identity is taut.
* `TauCeti.IsTautMap.comp`: taut maps compose through a locally spectral space.
* `Homeomorph.tautSpace`: tautness transfers along a homeomorphism.
* `TauCeti.IsTautMap.tautSpace`: a taut map to a taut space has taut source.

## References

* K. Kedlaya and R. Liu, *Relative p-adic Hodge theory: Foundations*, Definition 8.1.10
  and Remark 8.1.11.
-/

public section

open Set

namespace TauCeti

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A **taut map** is a locally spectral map whose preimage of each taut open subspace is taut. -/
structure IsTautMap (f : X → Y) : Prop where
  /-- A taut map is locally spectral. -/
  isLocallySpectralMap : IsLocallySpectralMap f
  /-- The preimage of any taut open subspace is taut. -/
  tautSpace_preimage {W : Set Y} : IsOpen W → TautSpace W → TautSpace (f ⁻¹' W)

/-- The identity map is taut. -/
@[simp]
theorem isTautMap_id : IsTautMap (id : X → X) := by
  refine ⟨isLocallySpectralMap_id, fun {_} _ hW ↦ ?_⟩
  rw [preimage_id]
  exact hW

/-- Taut maps compose when the intermediate space is locally spectral. -/
theorem IsTautMap.comp {g : Y → Z} {f : X → Y} (hg : IsTautMap g) (hf : IsTautMap f)
    (hY : IsLocallySpectralSpace Y) : IsTautMap (g ∘ f) := by
  refine ⟨IsLocallySpectralMap.comp hY hg.isLocallySpectralMap hf.isLocallySpectralMap,
    fun {_} hWo hW ↦ ?_⟩
  rw [preimage_comp]
  exact hf.tautSpace_preimage (hWo.preimage hg.isLocallySpectralMap.continuous)
    (hg.tautSpace_preimage hWo hW)

/-- Tautness is preserved by a homeomorphism. -/
theorem _root_.Homeomorph.tautSpace (e : X ≃ₜ Y) [TautSpace Y] : TautSpace X := by
  let : QuasiSeparatedSpace X := QuasiSeparatedSpace.of_isOpenEmbedding e.isOpenEmbedding
  refine ⟨fun {_} ho hc ↦ ?_⟩
  rw [← e.isCompact_image, e.image_closure]
  exact TautSpace.isCompact_closure_of_isOpen (e.isOpen_image.mpr ho) (e.isCompact_image.mpr hc)

/-- A taut map to a taut space has taut source. -/
theorem IsTautMap.tautSpace {f : X → Y} (hf : IsTautMap f) [TautSpace Y] : TautSpace X := by
  have hX := hf.tautSpace_preimage isOpen_univ (Homeomorph.Set.univ Y).tautSpace
  rw [preimage_univ] at hX
  exact (Homeomorph.Set.univ X).symm.tautSpace

end TauCeti
