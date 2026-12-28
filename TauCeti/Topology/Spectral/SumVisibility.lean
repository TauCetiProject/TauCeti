/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Spectral.InverseTopology

/-!
# Weak visibility on disjoint unions

The spectrum of a binary product of tensor-triangulated categories splits as a disjoint union.
Weak noetherianity can be checked on each summand, even for an indexed disjoint union.
We transport weak visibility by taking images of compact opens and proper inverse-closed sets.
-/

public section

open Set Topology TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

namespace TauCeti

/-- An open embedding sends proper inverse-closed sets to inverse-closed sets.
Excluding the whole space ensures a compact open bound even for points outside the image. -/
theorem isClosed_inverseTopology_image_of_ne_univ {f : X → Y} (hf : IsOpenEmbedding f)
    {s : Set X} (hs : IsClosed[inverseTopology X] s) (hne : s ≠ univ) :
    IsClosed[inverseTopology Y] (f '' s) := by
  obtain ⟨S, hS, he⟩ := isOpen_inverseTopology_iff_sUnion.mp hs.isOpen_compl
  apply @IsClosed.mk Y (inverseTopology Y)
  refine (@isOpen_iff_forall_mem_open Y (inverseTopology Y) _).2 fun y hy ↦ ?_
  have aux : ∃ t ∈ S, y ∉ f '' tᶜ := by
    by_cases h : y ∈ range f
    · obtain ⟨x, rfl⟩ := h
      have hx : x ∈ sᶜ := fun hx ↦ hy (mem_image_of_mem f hx)
      obtain ⟨t, ht, hxt⟩ := mem_sUnion.mp (he ▸ hx : x ∈ ⋃₀ S)
      exact ⟨t, ht, fun hm ↦ hf.injective.mem_set_image.mp hm hxt⟩
    · obtain ⟨x, hx⟩ := nonempty_compl.mpr hne
      obtain ⟨t, ht, _⟩ := mem_sUnion.mp (he ▸ hx : x ∈ ⋃₀ S)
      exact ⟨t, ht, fun hm ↦ h (image_subset_range _ _ hm)⟩
  obtain ⟨t, ht, hyt⟩ := aux
  have sub : t ⊆ sᶜ := he.symm ▸ subset_sUnion_of_mem ht
  refine ⟨(f '' tᶜ)ᶜ, compl_subset_compl.mpr (image_mono ?_), ?_, hyt⟩
  · exact fun x hx hxt ↦ sub hxt hx
  · exact (isClosed_inverseTopology_of_isOpen (hf.isOpenMap _ (hS t ht).1.isOpen_compl)
      ((hS t ht).2.image hf.continuous)).isOpen_compl

/-- A spectral open embedding preserves and reflects weak visibility. -/
theorem isLocallyClosed_singleton_inverseTopology_image_iff
    {f : X → Y} (hf : IsOpenEmbedding f) (hs : IsSpectralMap f) (x : X) :
    @IsLocallyClosed Y (inverseTopology Y) {f x} ↔
      @IsLocallyClosed X (inverseTopology X) {x} := by
  constructor
  · intro h
    have he : f ⁻¹' {f x} = {x} := by ext; simp [hf.injective.eq_iff]
    rw [← he]
    exact @IsLocallyClosed.preimage X Y (inverseTopology X) (inverseTopology Y)
      _ h f hs.continuous_inverseTopology
  rintro ⟨A, B, hA, hB, he⟩
  have hx : x ∈ A ∩ B := he ▸ mem_singleton x
  obtain ⟨S, hS, hEq⟩ := isOpen_inverseTopology_iff_sUnion.mp hA
  obtain ⟨t, ht, hxt⟩ := mem_sUnion.mp (hEq ▸ hx.1 : x ∈ ⋃₀ S)
  have sub : t ⊆ A := hEq.symm ▸ subset_sUnion_of_mem ht
  refine ⟨(f '' tᶜ)ᶜ, f '' B, ?_, ?_, ?_⟩
  · exact (isClosed_inverseTopology_of_isOpen (hf.isOpenMap _ (hS t ht).1.isOpen_compl)
      ((hS t ht).2.image hf.continuous)).isOpen_compl
  · by_cases h : B = univ
    · subst B
      have hu : univ = tᶜ ∪ {x} := by
        rw [he, inter_univ]
        exact (eq_univ_of_forall fun z ↦ or_iff_not_imp_left.mpr fun hz ↦
          sub (not_not.mp hz)).symm
      apply isClosed_inverseTopology_of_isOpen (hf.isOpenMap _ isOpen_univ)
      exact (hu.symm ▸ (hS t ht).2.union isCompact_singleton : IsCompact univ).image hf.continuous
    exact isClosed_inverseTopology_image_of_ne_univ hf hB h
  · refine Subset.antisymm (singleton_subset_iff.mpr ⟨?_, mem_image_of_mem f hx.2⟩) ?_
    · exact fun hm ↦ hf.injective.mem_set_image.mp hm hxt
    · rintro _ ⟨hy, z, hz, rfl⟩
      have hzt : z ∈ t := Classical.byContradiction fun hn ↦ hy (mem_image_of_mem f hn)
      exact congrArg f (mem_singleton_iff.mp (he.symm ▸ (show z ∈ A ∩ B from ⟨sub hzt, hz⟩)))

/-- An indexed disjoint union is weakly noetherian exactly when each summand is. -/
theorem forall_isLocallyClosed_singleton_inverseTopology_sigma_iff
    {ι : Type*} (Z : ι → Type*) [∀ i, TopologicalSpace (Z i)] :
    (∀ z : Σ i, Z i, @IsLocallyClosed _ (inverseTopology (Σ i, Z i)) {z}) ↔
      ∀ i (x : Z i), @IsLocallyClosed _ (inverseTopology (Z i)) {x} := by
  rw [Sigma.forall]
  exact forall_congr' fun _ ↦ forall_congr' fun x ↦
    isLocallyClosed_singleton_inverseTopology_image_iff .sigmaMk
      IsClosedEmbedding.sigmaMk.isProperMap.isSpectralMap x

end TauCeti
