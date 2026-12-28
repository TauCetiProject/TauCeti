/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Spectral.Visibility

/-!
# Weak visibility on disjoint unions

The spectrum of a product of tensor-triangulated categories splits as a disjoint union.
The weak noetherianity condition for Balmer–Favi support can therefore be checked on the
summands separately, even for an indexed disjoint union. We use the compact
open separating a point from its strict generalizations to transport weak visibility along a spectral
open embedding.
-/

public section

open Set Topology TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

namespace TauCeti

/-- A spectral open embedding preserves and reflects weak visibility. All generalizations
of a point of the image stay in the image because it is open. -/
theorem isLocallyClosed_singleton_inverseTopology_image_iff [PrespectralSpace Y]
    {f : X → Y} (hf : IsOpenEmbedding f) (hs : IsSpectralMap f) (x : X) :
    @IsLocallyClosed Y (inverseTopology Y) {f x} ↔
      @IsLocallyClosed X (inverseTopology X) {x} := by
  have := hf.prespectralSpace
  rw [isLocallyClosed_singleton_inverseTopology_iff, isLocallyClosed_singleton_inverseTopology_iff]
  constructor
  · rintro ⟨U, ho, hc, hx, h⟩
    exact ⟨f ⁻¹' U, ho.preimage hf.continuous, hs.isCompact_preimage_of_isOpen ho hc, hx,
      fun y hy hne ↦ h (f y) (hy.map hf.continuous) (hf.injective.ne hne)⟩
  · rintro ⟨U, ho, hc, hx, h⟩
    refine ⟨f '' U, hf.isOpenMap _ ho, hc.image hf.continuous,
      fun he ↦ hx (hf.injective.mem_set_image.mp he), ?_⟩
    intro y hy hne
    obtain ⟨z, rfl⟩ := hy.mem_open hf.isOpen_range (mem_range_self x)
    exact mem_image_of_mem f (h z (hf.toIsInducing.specializes_iff.mp hy)
      (fun he ↦ hne (congrArg f he)))

/-- An indexed disjoint union is weakly noetherian exactly when each summand is. -/
theorem forall_isLocallyClosed_singleton_inverseTopology_sigma_iff
    {ι : Type*} (Z : ι → Type*) [∀ i, TopologicalSpace (Z i)] [∀ i, PrespectralSpace (Z i)] :
    (∀ z : Σ i, Z i, @IsLocallyClosed _ (inverseTopology (Σ i, Z i)) {z}) ↔
      ∀ i (x : Z i), @IsLocallyClosed _ (inverseTopology (Z i)) {x} := by
  rw [Sigma.forall]
  exact forall_congr' fun _ ↦ forall_congr' fun x ↦
    isLocallyClosed_singleton_inverseTopology_image_iff .sigmaMk
      IsClosedEmbedding.sigmaMk.isProperMap.isSpectralMap x

end TauCeti
