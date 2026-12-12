/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Basic

/-!
# Applying an augmentation to a braided tensor factor

A scalar-valued augmentation supported in degree zero can be applied to either factor of a
braided tensor product as an algebra homomorphism. The bicharacter acts trivially in degree zero.
-/

public section

noncomputable section

namespace TauCeti.BraidedTensorProduct

variable {R G H A B : Type*} [CommSemiring R] [AddMonoid G] [AddMonoid H]
    [DecidableEq G] [DecidableEq H] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
variable (𝒜 : G → Submodule R A) (ℬ : H → Submodule R B) [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
variable (χ : AddChar H (AddChar G R))

/-- Evaluate the first factor at an algebra homomorphism to scalars supported in degree zero. -/
def augmentLeft (ε : A →ₐ[R] R) (hε : ∀ ⦃i a⦄, i ≠ 0 → a ∈ 𝒜 i → ε a = 0) :
    BraidedTensorProduct R 𝒜 ℬ χ →ₐ[R] B :=
  lift 𝒜 ℬ χ ((Algebra.ofId R B).comp ε) (AlgHom.id R B) <| by
    intro i j a ha b _
    by_cases hi : i = 0
    · simpa [hi] using (Algebra.commutes (ε a) b).symm
    · simp [hε hi ha]

/-- Evaluate the second factor at an algebra homomorphism to scalars supported in degree zero. -/
def augmentRight (ε : B →ₐ[R] R) (hε : ∀ ⦃j b⦄, j ≠ 0 → b ∈ ℬ j → ε b = 0) :
    BraidedTensorProduct R 𝒜 ℬ χ →ₐ[R] A :=
  lift 𝒜 ℬ χ (AlgHom.id R A) ((Algebra.ofId R A).comp ε) <| by
    intro i j a _ b hb
    by_cases hj : j = 0
    · simpa [hj] using (Algebra.commutes (ε b) a)
    · simp [hε hj hb]

@[simp]
theorem augmentLeft_tmul (ε : A →ₐ[R] R) (hε : ∀ ⦃i a⦄, i ≠ 0 → a ∈ 𝒜 i → ε a = 0)
    (a : A) (b : B) : augmentLeft 𝒜 ℬ χ ε hε (tmul 𝒜 ℬ χ a b) = ε a • b := by
  simp [augmentLeft, Algebra.smul_def]

@[simp]
theorem augmentRight_tmul (ε : B →ₐ[R] R) (hε : ∀ ⦃j b⦄, j ≠ 0 → b ∈ ℬ j → ε b = 0)
    (a : A) (b : B) : augmentRight 𝒜 ℬ χ ε hε (tmul 𝒜 ℬ χ a b) = ε b • a := by
  simp [augmentRight, Algebra.smul_def, Algebra.commutes]

/-- On the underlying tensor product, left augmentation contracts the first factor with
the augmentation map. -/
theorem augmentLeft_toLinearMap_eq (ε : A →ₐ[R] R)
    (hε : ∀ ⦃i a⦄, i ≠ 0 → a ∈ 𝒜 i → ε a = 0) :
    (augmentLeft 𝒜 ℬ χ ε hε).toLinearMap =
      (TensorProduct.lid R B).toLinearMap ∘ₗ ε.toLinearMap.rTensor B ∘ₗ
        (ofLinearEquiv 𝒜 ℬ χ).symm.toLinearMap := by
  apply linearMap_ext
  intro a b
  simp

/-- On the underlying tensor product, right augmentation contracts the second factor with
the augmentation map. -/
theorem augmentRight_toLinearMap_eq (ε : B →ₐ[R] R)
    (hε : ∀ ⦃j b⦄, j ≠ 0 → b ∈ ℬ j → ε b = 0) :
    (augmentRight 𝒜 ℬ χ ε hε).toLinearMap =
      (TensorProduct.rid R A).toLinearMap ∘ₗ ε.toLinearMap.lTensor A ∘ₗ
        (ofLinearEquiv 𝒜 ℬ χ).symm.toLinearMap := by
  apply linearMap_ext
  intro a b
  simp

end TauCeti.BraidedTensorProduct
