/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Grading

/-!
# Applying an augmentation to a braided tensor factor

A scalar-valued augmentation supported in degree zero can be applied to either factor of a
braided tensor product as an algebra homomorphism. The bicharacter acts trivially in degree zero.
The two homomorphisms are natural with respect to homomorphisms of the factors that are compatible
with the augmentations. The composite of an augmentation supported in degree zero with a graded
homomorphism is again supported in degree zero.
-/

public section

noncomputable section

/-- If an augmentation `ε` vanishes on the pieces of nonzero degree, then so does its composite
`ε π` with a graded algebra homomorphism `π`. -/
theorem GradedAlgHom.augmentation_comp_eq_zero_of_ne {ι R A B : Type*} [CommSemiring R]
    [AddMonoid ι] [DecidableEq ι] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
    {𝒜 : ι → Submodule R A} {ℬ : ι → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    (π : 𝒜 →ₐᵍ[R] ℬ) {ε : B →ₐ[R] R}
    (hε : ∀ ⦃i b⦄, i ≠ 0 → b ∈ ℬ i → ε b = 0) ⦃i : ι⦄ ⦃a : A⦄ (hi : i ≠ 0) (ha : a ∈ 𝒜 i) :
    ε.comp π.toAlgHom a = 0 := by
  rw [AlgHom.comp_apply, GradedAlgHom.coe_toAlgHom]
  exact hε hi (π.map_mem ha)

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

section Map

variable {𝒜 ℬ} {A' B' : Type*} [Semiring A'] [Semiring B'] [Algebra R A'] [Algebra R B']
  {𝒜' : G → Submodule R A'} {ℬ' : H → Submodule R B'} [GradedAlgebra 𝒜'] [GradedAlgebra ℬ']

/-- Naturality of the left augmentation: if `ε' f = ε`, then applying `ε'` to the first factor of
`(f ⊗ g) z` is `g` after applying `ε` to the first factor of `z`. -/
theorem augmentLeft_map {ε : A →ₐ[R] R} (hε : ∀ ⦃i a⦄, i ≠ 0 → a ∈ 𝒜 i → ε a = 0)
    {ε' : A' →ₐ[R] R} (hε' : ∀ ⦃i a⦄, i ≠ 0 → a ∈ 𝒜' i → ε' a = 0)
    {f : 𝒜 →ₐᵍ[R] 𝒜'} (hf : ε'.comp f.toAlgHom = ε) (g : ℬ →ₐᵍ[R] ℬ')
    (z : BraidedTensorProduct R 𝒜 ℬ χ) :
    augmentLeft 𝒜' ℬ' χ ε' hε' (map χ f g z) = g (augmentLeft 𝒜 ℬ χ ε hε z) := by
  subst hf
  induction z using BraidedTensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul a b => simp

/-- Naturality of the right augmentation: if `ε' g = ε`, then applying `ε'` to the second factor of
`(f ⊗ g) z` is `f` after applying `ε` to the second factor of `z`. -/
theorem augmentRight_map {ε : B →ₐ[R] R} (hε : ∀ ⦃j b⦄, j ≠ 0 → b ∈ ℬ j → ε b = 0)
    {ε' : B' →ₐ[R] R} (hε' : ∀ ⦃j b⦄, j ≠ 0 → b ∈ ℬ' j → ε' b = 0)
    (f : 𝒜 →ₐᵍ[R] 𝒜') {g : ℬ →ₐᵍ[R] ℬ'} (hg : ε'.comp g.toAlgHom = ε)
    (z : BraidedTensorProduct R 𝒜 ℬ χ) :
    augmentRight 𝒜' ℬ' χ ε' hε' (map χ f g z) = f (augmentRight 𝒜 ℬ χ ε hε z) := by
  subst hg
  induction z using BraidedTensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul a b => simp

end Map

section MapGraded

variable {R G A B A' B' : Type*} [CommSemiring R] [AddCommMonoid G] [DecidableEq G]
  [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
  [Semiring A'] [Semiring B'] [Algebra R A'] [Algebra R B']
  {𝒜 : G → Submodule R A} {ℬ : G → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {𝒜' : G → Submodule R A'} {ℬ' : G → Submodule R B'} [GradedAlgebra 𝒜'] [GradedAlgebra ℬ']
  (χ : AddChar G (AddChar G R))

/-- `augmentLeft_map` for `mapGraded`. -/
theorem augmentLeft_mapGraded {ε : A →ₐ[R] R} (hε : ∀ ⦃i a⦄, i ≠ 0 → a ∈ 𝒜 i → ε a = 0)
    {ε' : A' →ₐ[R] R} (hε' : ∀ ⦃i a⦄, i ≠ 0 → a ∈ 𝒜' i → ε' a = 0)
    {f : 𝒜 →ₐᵍ[R] 𝒜'} (hf : ε'.comp f.toAlgHom = ε) (g : ℬ →ₐᵍ[R] ℬ')
    (z : BraidedTensorProduct R 𝒜 ℬ χ) :
    augmentLeft 𝒜' ℬ' χ ε' hε' (mapGraded χ f g z) = g (augmentLeft 𝒜 ℬ χ ε hε z) := by
  rw [← GradedAlgHom.coe_toAlgHom, mapGraded_toAlgHom, augmentLeft_map χ hε hε' hf]

/-- `augmentRight_map` for `mapGraded`. -/
theorem augmentRight_mapGraded {ε : B →ₐ[R] R} (hε : ∀ ⦃j b⦄, j ≠ 0 → b ∈ ℬ j → ε b = 0)
    {ε' : B' →ₐ[R] R} (hε' : ∀ ⦃j b⦄, j ≠ 0 → b ∈ ℬ' j → ε' b = 0)
    (f : 𝒜 →ₐᵍ[R] 𝒜') {g : ℬ →ₐᵍ[R] ℬ'} (hg : ε'.comp g.toAlgHom = ε)
    (z : BraidedTensorProduct R 𝒜 ℬ χ) :
    augmentRight 𝒜' ℬ' χ ε' hε' (mapGraded χ f g z) = f (augmentRight 𝒜 ℬ χ ε hε z) := by
  rw [← GradedAlgHom.coe_toAlgHom, mapGraded_toAlgHom, augmentRight_map χ hε hε' f hg]

end MapGraded

end TauCeti.BraidedTensorProduct
