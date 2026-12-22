/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Grading
public import TauCeti.RingTheory.GradedAlgebra.Coarsen

/-!
# Braided tensor products and change of grading

Let `φ : G →+ H` be a homomorphism, `χ'` a bicharacter on `H` and `χ` its pullback to `G`. The
braided tensor product of two `G`-graded algebras for `χ` maps to their braided tensor product for
`χ'`, where both algebras are graded by `H` through `φ`, by `a ⊗ b ↦ a ⊗ b`. Hence a graded
homomorphism to the first, such as a braided coproduct, gives one to the second. The comparison
homomorphism is defined for two homomorphisms `φ` and `ψ`, one for each factor.

## Main definitions

* `TauCeti.BraidedTensorProduct.coarsen`: the comparison homomorphism `a ⊗ b ↦ a ⊗ b`.
* `TauCeti.BraidedTensorProduct.coarsenHom`: a graded homomorphism to a braided tensor product,
  regraded through `φ`.
-/

public section

noncomputable section

namespace TauCeti.BraidedTensorProduct

section Coarsen

variable {R G₁ G₂ H₁ H₂ A B : Type*} [CommSemiring R] [AddMonoid G₁] [AddMonoid G₂]
  [AddMonoid H₁] [AddMonoid H₂] [DecidableEq G₁] [DecidableEq G₂] [DecidableEq H₁] [DecidableEq H₂]
  [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  (𝒜 : G₁ → Submodule R A) [GradedAlgebra 𝒜] (ℬ : G₂ → Submodule R B) [GradedAlgebra ℬ]
  {χ : AddChar G₂ (AddChar G₁ R)} {χ' : AddChar H₂ (AddChar H₁ R)} {φ : G₁ →+ H₁} {ψ : G₂ →+ H₂}
  (hχ : ∀ j i, χ j i = χ' (ψ j) (φ i))

/-- The homomorphism `a ⊗ b ↦ a ⊗ b` from the braided tensor product for the pullback of a
bicharacter along `φ` and `ψ` to the braided tensor product of the algebras regraded through `φ`
and `ψ`. -/
def coarsen : BraidedTensorProduct R 𝒜 ℬ χ →ₐ[R]
    BraidedTensorProduct R (coarsenGrading 𝒜 φ) (coarsenGrading ℬ ψ) χ' :=
  lift 𝒜 ℬ χ (includeLeft _ _ χ') (includeRight _ _ χ') fun i j _ ha _ hb ↦ by
    rw [hχ, includeRight_mul_includeLeft_of_mem _ _ χ' (mem_coarsenGrading_of_mem φ ha)
      (mem_coarsenGrading_of_mem ψ hb)]

@[simp]
theorem coarsen_tmul (a : A) (b : B) : coarsen 𝒜 ℬ hχ (tmul 𝒜 ℬ χ a b) =
    tmul (coarsenGrading 𝒜 φ) (coarsenGrading ℬ ψ) χ' a b := by
  rw [coarsen, lift_tmul, includeLeft_apply, includeRight_apply, tmul_one_mul_one_tmul]

end Coarsen

section Hom

variable {R G H A B C : Type*} [CommSemiring R] [AddCommMonoid G] [AddCommMonoid H]
  [DecidableEq G] [DecidableEq H] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  [Semiring C] [Algebra R C]
  (𝒜 : G → Submodule R A) [GradedAlgebra 𝒜] (ℬ : G → Submodule R B) [GradedAlgebra ℬ]
  {𝒞 : G → Submodule R C} [GradedAlgebra 𝒞]
  {χ : AddChar G (AddChar G R)} {χ' : AddChar H (AddChar H R)} {φ : G →+ H}
  (hχ : ∀ j i, χ j i = χ' (φ j) (φ i))

/-- The comparison homomorphism carries total degree `g` to total degree `φ g`. -/
theorem coarsen_mem_grading {g : G} {x : BraidedTensorProduct R 𝒜 ℬ χ}
    (hx : x ∈ grading 𝒜 ℬ χ g) :
    coarsen 𝒜 ℬ hχ x ∈ grading (coarsenGrading 𝒜 φ) (coarsenGrading ℬ φ) χ' (φ g) := by
  refine grading_le 𝒜 ℬ χ (M := (grading (coarsenGrading 𝒜 φ) (coarsenGrading ℬ φ) χ'
    (φ g)).comap (coarsen 𝒜 ℬ hχ).toLinearMap) (fun i j hij a ha b hb ↦ ?_) hx
  rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, coarsen_tmul, ← hij, map_add]
  exact tmul_mem_grading _ _ χ' (mem_coarsenGrading_of_mem φ ha) (mem_coarsenGrading_of_mem φ hb)

variable {𝒜 ℬ}

/-- A graded homomorphism to a braided tensor product, regraded through `φ`. -/
def coarsenHom (Δ : 𝒞 →ₐᵍ[R] grading 𝒜 ℬ χ) :
    coarsenGrading 𝒞 φ →ₐᵍ[R] grading (coarsenGrading 𝒜 φ) (coarsenGrading ℬ φ) χ' where
  toAlgHom := (coarsen 𝒜 ℬ hχ).comp Δ.toAlgHom
  map_mem {k x} hx := by
    refine coarsenGrading_le_iff (N := (grading (coarsenGrading 𝒜 φ) (coarsenGrading ℬ φ) χ'
      k).comap ((coarsen 𝒜 ℬ hχ).comp Δ.toAlgHom).toLinearMap) |>.mpr (fun i hi y hy ↦ ?_) hx
    subst hi
    exact coarsen_mem_grading 𝒜 ℬ hχ (Δ.map_mem hy)

@[simp]
theorem coarsenHom_apply (Δ : 𝒞 →ₐᵍ[R] grading 𝒜 ℬ χ) (c : C) :
    coarsenHom hχ Δ c = coarsen 𝒜 ℬ hχ (Δ c) :=
  (rfl)

end Hom

end TauCeti.BraidedTensorProduct
