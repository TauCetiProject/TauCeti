/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.FreeGradedCommutative
public import TauCeti.Algebra.Homology.DG.Algebra.Augmentation
public import TauCeti.Algebra.Homology.DG.Algebra.Connected
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Adjoin

/-!
# Connectedness and DG augmentations of free graded-commutative algebras

With positive-degree generators, the only degree-zero cochains are scalars, so the DG algebra
is cohomologically connected (Morgan, *The algebraic topology of smooth algebraic varieties*, §5).

The existing algebra augmentation becomes a DG augmentation whenever the free graded algebra
has a differential. Positive generator degrees identify its augmentation ideal with the positive
part; positivity is not needed to construct the augmentation itself.
-/

public section

namespace TauCeti.IsFreeGradedCommutative

section Connectedness

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] [LinearOrder ι]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {x : ι → A} {deg : ι → ℕ}

/-- A DG algebra free graded-commutative on generators of strictly positive degrees is
cohomologically connected. No triangularity condition on the differential is needed. -/
theorem isCohomologicallyConnected (hx : IsFreeGradedCommutative 𝒜 x deg)
    (hdeg : ∀ i, 0 < deg i) (h : IsDGAlgebra 𝒜 d) : h.IsCohomologicallyConnected := by
  have hneg : 𝒜 (-1) = ⊥ := hx.eq_bot_of_neg (by decide)
  rw [h.isCohomologicallyConnected_iff_of_le_ker (hneg.trans_le bot_le)]
  intro a ha _
  rw [hx.eq_span_one_of_pos hdeg, Submodule.mem_span_singleton] at ha
  obtain ⟨r, rfl⟩ := ha
  have hinj := hx.linearIndependent.smul_left_injective ⟨0, fun _ _ ↦ zero_le_one⟩
  simp only [standardMonomial_zero] at hinj
  simp only [Algebra.algebraMap_eq_smul_one]
  exact ⟨r, rfl, fun s hs ↦ hinj hs⟩

end Connectedness

variable {K A ι : Type*} [CommRing K] [Invertible (2 : K)] [Ring A] [Algebra K A]
  [LinearOrder ι] {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜]
  {x : ι → A} {deg : ι → ℕ} {d : A →ₗ[K] A}

/-- The algebra augmentation of a free nonnegatively graded DG algebra as a DG morphism. -/
noncomputable def dgAugmentation (hx : IsFreeGradedCommutative 𝒜 x deg)
    (hA : IsDGAlgebra 𝒜 d) : DGAlgAugmentation hA :=
  DGAlgHom.ofAdjoinRangeEqTop hA (isDGAlgebra_trivialGrading K)
    hx.augmentation hx.adjoin_range_eq_top hx.mem
    (fun i ↦ by rw [hx.augmentation_x]; exact zero_mem _)
    (fun i ↦ by
      rw [LinearMap.zero_apply]
      exact (hx.augmentation_eq_zero_of_mem_positivePart
        (mem_positivePart_of_mem (by omega) (hA.map_mem (hx.mem i)))).symm)

/-- The DG augmentation evaluates by the existing algebra augmentation. -/
@[simp]
theorem dgAugmentation_apply (hx : IsFreeGradedCommutative 𝒜 x deg)
    (hA : IsDGAlgebra 𝒜 d) (a : A) : hx.dgAugmentation hA a = hx.augmentation a := by
  simp only [dgAugmentation, DGAlgHom.coe_ofAdjoinRangeEqTop]

/-- The underlying algebra map of the DG augmentation is the existing algebra augmentation. -/
@[simp]
theorem dgAugmentation_toAlgHom (hx : IsFreeGradedCommutative 𝒜 x deg)
    (hA : IsDGAlgebra 𝒜 d) :
    (hx.dgAugmentation hA).toGradedAlgHom.toAlgHom = hx.augmentation :=
  AlgHom.ext fun _ ↦ by simp

/-- For positive-degree generators, the DG augmentation ideal is the positive part. -/
theorem mem_dgAugmentation_augmentationIdeal_iff (hx : IsFreeGradedCommutative 𝒜 x deg)
    (hA : IsDGAlgebra 𝒜 d) (hdeg : ∀ i, 0 < deg i) (a : A) :
    a ∈ (hx.dgAugmentation hA).augmentationIdeal ↔ a ∈ positivePart 𝒜 := by
  rw [DGAlgAugmentation.mem_augmentationIdeal, dgAugmentation_apply]
  rw [← hx.ker_augmentation hdeg]
  exact (LinearMap.mem_ker (f := hx.augmentation.toLinearMap)).symm

end TauCeti.IsFreeGradedCommutative
