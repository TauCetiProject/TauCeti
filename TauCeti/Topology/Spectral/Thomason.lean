/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Spectral.InverseTopology

import TauCeti.Topology.LocallyClosed

/-!
# Thomason subsets and weakly visible points

Thomason subsets are unions of closed sets with quasi-compact complement. They are precisely
the open subsets of the inverse topology (`TauCeti.isOpen_inverseTopology_iff_sUnion`). A point is
visible when its closure in the original topology is Thomason, and weakly visible when its singleton
is a difference of two Thomason subsets, equivalently locally closed in the inverse topology
(`TauCeti.isLocallyClosed_iff_exists_sdiff`).

In a Noetherian space all specialization-closed subsets are Thomason, so every point is visible.
In a T0 prespectral space each visible point is weakly visible, so in particular every point of a
Noetherian T0 space is weakly visible. The inverse topology of a T1 prespectral space is T1,
giving another class of spaces with every point weakly visible.

## References

* P. Balmer and G. Favi, *Generalized tensor idempotents and the telescope conjecture*,
  Proc. Lond. Math. Soc. 102 (2011), 1161-1185, Definitions 5.7 and 7.9, Proposition 7.13.
* T. Barthel, D. Heard and B. Sanders, *Stratification in tensor triangular geometry with
  applications to spectral Mackey functors*, Camb. J. Math. 11 (2023), Definition 2.3.
-/

public section

open Set Topology TopologicalSpace

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- In a Noetherian space the Thomason subsets are exactly the specialization-closed subsets. -/
theorem isOpen_inverseTopology_iff_stableUnderSpecialization [NoetherianSpace X] {s : Set X} :
    IsOpen[inverseTopology X] s ↔ StableUnderSpecialization s := by
  refine ⟨stableUnderSpecialization_of_isOpen_inverseTopology, fun h ↦ ?_⟩
  obtain ⟨S, hS, hEq⟩ := stableUnderSpecialization_iff_exists_sUnion_eq.mp h
  exact isOpen_inverseTopology_iff_sUnion.mpr
    ⟨S, fun t ht ↦ ⟨hS t ht, NoetherianSpace.isCompact _⟩, hEq.symm⟩

/-- A visible point of a T0 prespectral space is weakly visible. The singleton is the intersection
of its original closure with its inverse closure, since specialization is antisymmetric. -/
theorem isLocallyClosed_singleton_inverseTopology_of_isOpen_closure [PrespectralSpace X]
    [T0Space X] (x : X) (hx : IsOpen[inverseTopology X] (closure ({x} : Set X))) :
    @IsLocallyClosed X (inverseTopology X) ({x} : Set X) := by
  refine (@isLocallyClosed_iff_exists_sdiff X (inverseTopology X) {x}).mpr
    ⟨closure {x}, (@closure X (inverseTopology X) {x})ᶜ, hx,
      @IsClosed.isOpen_compl X (inverseTopology X) _ (@isClosed_closure X (inverseTopology X) _),
      ?_⟩
  rw [Set.sdiff_eq, compl_compl]
  ext y
  constructor
  · intro hy
    exact ⟨subset_closure hy, @subset_closure X (inverseTopology X) _ _ hy⟩
  · intro hy
    exact mem_singleton_iff.mpr ((specializes_inverseTopology_iff.mp
      ((@specializes_iff_mem_closure X (inverseTopology X) x y).mpr hy.2)).antisymm
        (specializes_iff_mem_closure.mpr hy.1)).eq

/-- Every point of a Noetherian space is visible: its closure is Thomason, because the complement
of the closure is quasi-compact. -/
theorem isOpen_closure_singleton_inverseTopology_of_noetherian [NoetherianSpace X] (x : X) :
    IsOpen[inverseTopology X] (closure ({x} : Set X)) :=
  isOpen_inverseTopology_of_isClosed isClosed_closure (NoetherianSpace.isCompact _)

/-- Every point of a Noetherian T0 space is weakly visible, since it is visible. -/
theorem isLocallyClosed_singleton_inverseTopology_of_noetherian [NoetherianSpace X] [T0Space X]
    (x : X) : @IsLocallyClosed X (inverseTopology X) ({x} : Set X) := by
  exact isLocallyClosed_singleton_inverseTopology_of_isOpen_closure x
    (isOpen_closure_singleton_inverseTopology_of_noetherian x)

/-- Every point of a T1 prespectral space is weakly visible. -/
theorem isLocallyClosed_singleton_inverseTopology_of_t1 [PrespectralSpace X] [T1Space X]
    (x : X) : @IsLocallyClosed X (inverseTopology X) ({x} : Set X) := by
  exact @IsClosed.isLocallyClosed X {x} (inverseTopology X)
    (@isClosed_singleton X (inverseTopology X) (t1Space_inverseTopology (X := X)) x)

variable {Y : Type*} [TopologicalSpace Y]

/-- Open embeddings preserve weak visibility, even when they are not spectral. -/
theorem _root_.Topology.IsOpenEmbedding.isLocallyClosed_singleton_inverseTopology_image
    {f : X → Y} (hf : IsOpenEmbedding f) {x : X}
    (hx : @IsLocallyClosed X (inverseTopology X) {x}) :
    @IsLocallyClosed Y (inverseTopology Y) {f x} := by
  obtain ⟨A, B, hA, hB, he⟩ := hx
  have hx : x ∈ A ∩ B := he ▸ mem_singleton x
  refine ⟨(f '' Aᶜ)ᶜ, f '' B, ?_, ?_, ?_⟩
  · exact (hf.isClosed_inverseTopology_image_of_ne_univ
      (@IsOpen.isClosed_compl X (inverseTopology X) A hA)
      (compl_ne_univ.mpr ⟨x, hx.1⟩)).isOpen_compl
  · by_cases h : B = univ
    · subst B
      obtain ⟨S, hS, hEq⟩ := isOpen_inverseTopology_iff_sUnion.mp hA
      obtain ⟨t, ht, _⟩ := mem_sUnion.mp (hEq ▸ hx.1 : x ∈ ⋃₀ S)
      have sub : t ⊆ A := hEq.symm ▸ subset_sUnion_of_mem ht
      have hu : univ = tᶜ ∪ {x} := by
        rw [he, inter_univ]
        exact (eq_univ_of_forall fun z ↦ or_iff_not_imp_left.mpr fun hz ↦
          sub (not_not.mp hz)).symm
      apply isClosed_inverseTopology_of_isOpen (hf.isOpenMap _ isOpen_univ)
      exact (hu.symm ▸ (hS t ht).2.union isCompact_singleton : IsCompact univ).image hf.continuous
    exact hf.isClosed_inverseTopology_image_of_ne_univ hB h
  · rw [← image_singleton, he, inter_comm A, ← Set.sdiff_compl, image_sdiff hf.injective,
      Set.sdiff_eq, inter_comm]

/-- A spectral open embedding preserves and reflects weak visibility. -/
theorem _root_.Topology.IsOpenEmbedding.isLocallyClosed_singleton_inverseTopology_image_iff
    {f : X → Y} (hf : IsOpenEmbedding f) (hs : IsSpectralMap f) (x : X) :
    @IsLocallyClosed Y (inverseTopology Y) {f x} ↔
      @IsLocallyClosed X (inverseTopology X) {x} := by
  refine ⟨fun h ↦ ?_, hf.isLocallyClosed_singleton_inverseTopology_image⟩
  rw [← preimage_image_eq {x} hf.injective, image_singleton]
  exact @IsLocallyClosed.preimage X Y (inverseTopology X) (inverseTopology Y)
    _ h f hs.continuous_inverseTopology

/-- An indexed disjoint union is weakly noetherian exactly when each summand is. -/
theorem forall_isLocallyClosed_singleton_inverseTopology_sigma_iff
    {ι : Type*} (Z : ι → Type*) [∀ i, TopologicalSpace (Z i)] :
    (∀ z : Σ i, Z i, @IsLocallyClosed _ (inverseTopology (Σ i, Z i)) {z}) ↔
      ∀ i (x : Z i), @IsLocallyClosed _ (inverseTopology (Z i)) {x} := by
  rw [Sigma.forall]
  exact forall_congr' fun _ ↦ forall_congr' fun x ↦
    IsOpenEmbedding.sigmaMk.isLocallyClosed_singleton_inverseTopology_image_iff
      IsClosedEmbedding.sigmaMk.isProperMap.isSpectralMap x

end TauCeti
