/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Basic

import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Grading

/-!
# The flip of a braided tensor product along antimultiplicative maps

Let `τ : A → C` and `σ : B → D` be linear maps. This file defines the linear map
`A ⊗_χ B → D ⊗_χ' C`, `a ⊗ b ↦ σ b ⊗ τ a`. If `τ` and `σ` reverse products and preserve the degrees,
and `χ' i j = χ j i`, then this map reverses products. No inverse of `χ` is needed, in contrast to
the braided swap `TauCeti.BraidedTensorProduct.comm`, which preserves products.

As an application, let `A` and `C` have algebra homomorphisms `Δ` and `Δ'` to their braided tensor
squares for `χ` and `χ'`, for instance braided coproducts, where again `χ' i j = χ j i`. Let
`τ : A → C` be a linear map that reverses products, preserves the degrees and satisfies `τ 1 = 1`.
If `Δ' (τ a)` is the image of `Δ a` under `x ⊗ y ↦ τ y ⊗ τ x` for all `a` in a set of generators of
`A`, then this holds for all `a` in `A`.

## Main definitions

* `TauCeti.BraidedTensorProduct.flipMap`: the map `a ⊗ b ↦ σ b ⊗ τ a`.

## Main results

* `TauCeti.BraidedTensorProduct.flipMap_mul`: it reverses products, if `τ` and `σ` do, both
  preserve the degrees and `χ' i j = χ j i`.
* `TauCeti.BraidedTensorProduct.apply_eq_flipMap_of_adjoin_eq_top`: the criterion on generators.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.2.8.
-/

public section

open scoped TensorProduct

noncomputable section

namespace TauCeti.BraidedTensorProduct

section Linear

variable {R G₁ G₂ A B C D : Type*} [CommSemiring R] [AddMonoid G₁] [AddMonoid G₂]
  [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C] [AddCommMonoid D]
  [Module R A] [Module R B] [Module R C] [Module R D]
  {𝒜 : G₁ → Submodule R A} {ℬ : G₂ → Submodule R B}
  {𝒞 : G₁ → Submodule R C} {𝒟 : G₂ → Submodule R D}
  {χ : AddChar G₂ (AddChar G₁ R)} {χ' : AddChar G₁ (AddChar G₂ R)}

/-- The linear map `A ⊗_χ B → D ⊗_χ' C`, `a ⊗ b ↦ σ b ⊗ τ a`, for linear maps `τ : A → C` and
`σ : B → D`. -/
def flipMap (τ : A →ₗ[R] C) (σ : B →ₗ[R] D) :
    BraidedTensorProduct R 𝒜 ℬ χ →ₗ[R] BraidedTensorProduct R 𝒟 𝒞 χ' :=
  (ofLinearEquiv 𝒟 𝒞 χ').toLinearMap ∘ₗ TensorProduct.map σ τ ∘ₗ
    (TensorProduct.comm R A B).toLinearMap ∘ₗ (ofLinearEquiv 𝒜 ℬ χ).symm.toLinearMap

/-- On underlying tensors, `flipMap τ σ` is the exchange of the factors followed by `σ ⊗ τ`. -/
@[simp]
theorem toTensorProduct_flipMap (τ : A →ₗ[R] C) (σ : B →ₗ[R] D)
    (z : BraidedTensorProduct R 𝒜 ℬ χ) :
    (flipMap τ σ z : BraidedTensorProduct R 𝒟 𝒞 χ').toTensorProduct =
      TensorProduct.map σ τ (TensorProduct.comm R A B z.toTensorProduct) := by
  simp [flipMap]

@[simp]
theorem flipMap_tmul (τ : A →ₗ[R] C) (σ : B →ₗ[R] D) (a : A) (b : B) :
    (flipMap τ σ (tmul 𝒜 ℬ χ a b) : BraidedTensorProduct R 𝒟 𝒞 χ') = tmul 𝒟 𝒞 χ' (σ b) (τ a) :=
  BraidedTensorProduct.ext (by simp)

end Linear

section Algebra

variable {R G₁ G₂ A B C D : Type*} [CommSemiring R] [AddMonoid G₁] [AddMonoid G₂]
  [DecidableEq G₁] [DecidableEq G₂]
  [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B]
  [NonUnitalNonAssocSemiring C] [NonUnitalNonAssocSemiring D]
  [Module R A] [Module R B] [Module R C] [Module R D]
  [IsScalarTower R A A] [SMulCommClass R A A] [IsScalarTower R B B] [SMulCommClass R B B]
  [IsScalarTower R C C] [SMulCommClass R C C] [IsScalarTower R D D] [SMulCommClass R D D]
  {𝒜 : G₁ → Submodule R A} {ℬ : G₂ → Submodule R B}
  {𝒞 : G₁ → Submodule R C} {𝒟 : G₂ → Submodule R D}
  [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ]
  [DirectSum.Decomposition 𝒞] [DirectSum.Decomposition 𝒟]
  {χ : AddChar G₂ (AddChar G₁ R)} {χ' : AddChar G₁ (AddChar G₂ R)}
  {τ : A →ₗ[R] C} {σ : B →ₗ[R] D}

/-- Let `τ : A → C` and `σ : B → D` be linear maps that reverse products and preserve the degrees,
and let `χ' i j = χ j i`. Then the map `A ⊗_χ B → D ⊗_χ' C`, `a ⊗ b ↦ σ b ⊗ τ a`, reverses
products. -/
theorem flipMap_mul (hχ : ∀ i j, χ' i j = χ j i)
    (hτ : ∀ a a', τ (a * a') = τ a' * τ a) (hσ : ∀ b b', σ (b * b') = σ b' * σ b)
    (hτdeg : ∀ ⦃i a⦄, a ∈ 𝒜 i → τ a ∈ 𝒞 i) (hσdeg : ∀ ⦃j b⦄, b ∈ ℬ j → σ b ∈ 𝒟 j)
    (z w : BraidedTensorProduct R 𝒜 ℬ χ) :
    (flipMap τ σ (z * w) : BraidedTensorProduct R 𝒟 𝒞 χ') = flipMap τ σ w * flipMap τ σ z := by
  let F : BraidedTensorProduct R 𝒜 ℬ χ →ₗ[R] BraidedTensorProduct R 𝒟 𝒞 χ' := flipMap τ σ
  -- Both sides are bilinear, so homogeneous pure tensors suffice.
  have h : (LinearMap.mul R _).compr₂ F = ((LinearMap.mul R _).compl₁₂ F F).flip :=
    linearMap_ext_of_mem 𝒜 ℬ χ fun _ _ a _ b hb ↦
      linearMap_ext_of_mem 𝒜 ℬ χ fun _ _ a' ha' b' _ ↦ by
      simp only [LinearMap.compr₂_apply, LinearMap.flip_apply, LinearMap.compl₁₂_apply,
        LinearMap.mul_apply_apply, F]
      rw [tmul_mul_tmul_of_mem 𝒜 ℬ χ _ hb ha', map_smul, flipMap_tmul, flipMap_tmul, flipMap_tmul,
        tmul_mul_tmul_of_mem 𝒟 𝒞 χ' _ (hτdeg ha') (hσdeg hb), hτ, hσ, hχ]
  exact LinearMap.congr_fun₂ h z w

end Algebra

section Square

variable {R G A C : Type*} [CommSemiring R] [AddMonoid G] [DecidableEq G] [Semiring A] [Semiring C]
  [Algebra R A] [Algebra R C] {𝒜 : G → Submodule R A} {𝒞 : G → Submodule R C}
  [GradedAlgebra 𝒜] [GradedAlgebra 𝒞] {χ χ' : AddChar G (AddChar G R)}
  {Δ : A →ₐ[R] BraidedTensorProduct R 𝒜 𝒜 χ} {Δ' : C →ₐ[R] BraidedTensorProduct R 𝒞 𝒞 χ'}
  {τ : A →ₗ[R] C}

/-- **Antimultiplicative maps and the opposite coproduct.** Let `Δ : A → A ⊗_χ A` and
`Δ' : C → C ⊗_χ' C` be algebra homomorphisms, where `χ' i j = χ j i`, and let `τ : A → C` be a
linear map that preserves the unit and the degrees and reverses products. If `Δ' (τ a)` is
the image of `Δ a` under `x ⊗ y ↦ τ y ⊗ τ x` for all `a` in a set that generates `A`, then this
holds for all `a`. -/
theorem apply_eq_flipMap_of_adjoin_eq_top (hχ : ∀ i j, χ' i j = χ j i) (hone : τ 1 = 1)
    (hτ : ∀ a a', τ (a * a') = τ a' * τ a) (hdeg : ∀ ⦃i a⦄, a ∈ 𝒜 i → τ a ∈ 𝒞 i) {s : Set A}
    (hs : Algebra.adjoin R s = ⊤) (h : ∀ a ∈ s, Δ' (τ a) = flipMap τ τ (Δ a)) (a : A) :
    Δ' (τ a) = flipMap τ τ (Δ a) := by
  have hflip : (flipMap τ τ (1 : BraidedTensorProduct R 𝒜 𝒜 χ) : BraidedTensorProduct R 𝒞 𝒞 χ') =
      1 := by
    rw [← tmul_one_one, flipMap_tmul, hone, tmul_one_one]
  -- Both sides are algebra homomorphisms from `A` to the opposite algebra of `C ⊗_χ' C`.
  let F : A →ₐ[R] (BraidedTensorProduct R 𝒞 𝒞 χ')ᵐᵒᵖ :=
    .ofLinearMap ((MulOpposite.opLinearEquiv R).toLinearMap ∘ₗ Δ'.toLinearMap ∘ₗ τ)
      (by simp [hone]) fun a b ↦ by simp [hτ]
  let F' : A →ₐ[R] (BraidedTensorProduct R 𝒞 𝒞 χ')ᵐᵒᵖ :=
    .ofLinearMap ((MulOpposite.opLinearEquiv R).toLinearMap ∘ₗ flipMap τ τ ∘ₗ Δ.toLinearMap)
      (by simp [hflip]) fun a b ↦ by simp [flipMap_mul hχ hτ hτ hdeg hdeg]
  have hF : F = F' := AlgHom.ext_of_adjoin_eq_top hs fun a ha ↦ congrArg MulOpposite.op (h a ha)
  exact congrArg MulOpposite.unop (DFunLike.congr_fun hF a)

end Square

end TauCeti.BraidedTensorProduct
