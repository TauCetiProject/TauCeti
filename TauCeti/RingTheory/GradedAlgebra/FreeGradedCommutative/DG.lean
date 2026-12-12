/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.FreeGradedCommutative
public import TauCeti.Algebra.Homology.DG.Algebra.Augmentation
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Adjoin

/-!
# DG augmentations of free graded-commutative algebras

The existing algebra augmentation becomes a DG augmentation whenever the free graded algebra
has a differential. Positive generator degrees identify its augmentation ideal with the positive
part; positivity is not needed to construct the augmentation itself.
-/

public section

namespace TauCeti.IsFreeGradedCommutative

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
  AlgHom.ext fun a ↦ by simpa using hx.dgAugmentation_apply hA a

/-- For positive-degree generators, the DG augmentation ideal is the positive part. -/
theorem mem_dgAugmentation_augmentationIdeal_iff (hx : IsFreeGradedCommutative 𝒜 x deg)
    (hA : IsDGAlgebra 𝒜 d) (hdeg : ∀ i, 0 < deg i) (a : A) :
    a ∈ (hx.dgAugmentation hA).augmentationIdeal ↔ a ∈ positivePart 𝒜 := by
  rw [DGAlgAugmentation.mem_augmentationIdeal, dgAugmentation_apply]
  rw [← hx.ker_augmentation hdeg]
  exact (LinearMap.mem_ker (f := hx.augmentation.toLinearMap)).symm

end TauCeti.IsFreeGradedCommutative
