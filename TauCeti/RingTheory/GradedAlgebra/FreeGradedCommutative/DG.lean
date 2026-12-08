/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.FreeGradedCommutative
public import TauCeti.Algebra.Homology.DG.Algebra.Augmentation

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

/-- The algebra augmentation vanishes on a homogeneous element of nonzero degree. -/
private theorem augmentation_eq_zero_of_mem_of_ne_zero
    (hx : IsFreeGradedCommutative 𝒜 x deg) {p : ℤ} {a : A}
    (hp : p ≠ 0) (ha : a ∈ 𝒜 p) : hx.augmentation a = 0 := by
  rcases lt_or_gt_of_ne hp with hp | hp
  · have ha0 := (Submodule.eq_bot_iff _).1 (hx.eq_bot_of_neg hp) a ha
    simp only [ha0, map_zero]
  · exact hx.augmentation_eq_zero_of_mem_positivePart (mem_positivePart_of_mem hp ha)

/-- The algebra augmentation of a free nonnegatively graded DG algebra as a DG morphism. -/
noncomputable def dgAugmentation (hx : IsFreeGradedCommutative 𝒜 x deg)
    (hA : IsDGAlgebra 𝒜 d) : DGAlgAugmentation hA where
  toAlgHom := hx.augmentation
  map_mem := by
    intro p a ha
    apply (mem_trivialGrading_iff K K).2
    by_cases hp : p = 0
    · exact Or.inl hp
    · apply Or.inr
      exact hx.augmentation_eq_zero_of_mem_of_ne_zero hp ha
  map_d' a := by
    -- Unwrap the graded algebra morphism coercion and the zero target differential.
    change 0 = hx.augmentation (d a)
    exact (hx.augmentation_eq_zero_of_mem_positivePart
      (range_le_positivePart (n := 1) zero_lt_one
        (DirectSum.Decomposition.isInternal 𝒜).submodule_iSup_eq_top
        (fun _ hp ↦ hx.eq_bot_of_neg hp) hA.map_mem ⟨a, rfl⟩)).symm

/-- The underlying algebra map of the DG augmentation is the existing algebra augmentation. -/
@[simp]
theorem dgAugmentation_toAlgHom (hx : IsFreeGradedCommutative 𝒜 x deg)
    (hA : IsDGAlgebra 𝒜 d) :
    (hx.dgAugmentation hA).toGradedAlgHom.toAlgHom = hx.augmentation := by
  simp only [dgAugmentation]

/-- The DG augmentation evaluates by the existing algebra augmentation. -/
@[simp]
theorem dgAugmentation_apply (hx : IsFreeGradedCommutative 𝒜 x deg)
    (hA : IsDGAlgebra 𝒜 d) (a : A) : hx.dgAugmentation hA a = hx.augmentation a := by
  exact congrArg (fun f : A →ₐ[K] K ↦ f a) (hx.dgAugmentation_toAlgHom hA)

/-- For positive-degree generators, the DG augmentation ideal is the positive part. -/
theorem mem_dgAugmentation_augmentationIdeal_iff (hx : IsFreeGradedCommutative 𝒜 x deg)
    (hA : IsDGAlgebra 𝒜 d) (hdeg : ∀ i, 0 < deg i) (a : A) :
    a ∈ (hx.dgAugmentation hA).augmentationIdeal ↔ a ∈ positivePart 𝒜 := by
  rw [DGAlgAugmentation.mem_augmentationIdeal, dgAugmentation_apply]
  rw [← hx.ker_augmentation hdeg]
  exact (LinearMap.mem_ker (f := hx.augmentation.toLinearMap)).symm

end TauCeti.IsFreeGradedCommutative
