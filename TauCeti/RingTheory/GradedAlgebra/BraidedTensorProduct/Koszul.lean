/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.AddChar.Int
public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Grading
public import TauCeti.RingTheory.GradedAlgebra.TensorProduct

/-!
# The Koszul twist and graded tensor products

For internally ℤ-graded algebras over a commutative ring, possibly without units,
`BraidedTensorProduct.tmul_mul_tmul_of_mem` with `TauCeti.koszulBichar R` gives
`(a ⊗ b) (c ⊗ d) = (-1)^(|b||c|) (ac ⊗ bd)` for homogeneous `b` and `c`.
For unital factors, `BraidedTensorProduct.equivGradedTensorProduct` identifies this algebra
and its total grading with Mathlib's graded tensor product and `TauCeti.gradedTensorGrading`.
`BraidedTensorProduct.toGradedTensorProduct` bundles the forward map as a graded algebra map.

## References

* N. Bourbaki, *Algebra I*, Chapter III, §4.7, example (2).
-/

public section

open scoped TensorProduct

namespace TauCeti.BraidedTensorProduct

variable {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  (𝒜 : ℤ → Submodule R A) (ℬ : ℤ → Submodule R B) [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- For unital factors the identity on underlying tensors identifies the signed products. -/
noncomputable def equivGradedTensorProduct :
    BraidedTensorProduct R 𝒜 ℬ (koszulBichar R) ≃ₐ[R] (𝒜 ᵍ⊗[R] ℬ) :=
  let u := (ofLinearEquiv 𝒜 ℬ (koszulBichar R)).symm.trans (GradedTensorProduct.of R 𝒜 ℬ)
  AlgEquiv.ofLinearEquiv u <| by
    let f := lift 𝒜 ℬ (koszulBichar R) (GradedTensorProduct.includeLeft 𝒜 ℬ)
      (GradedTensorProduct.includeRight 𝒜 ℬ) fun _ _ _ ha _ hb ↦ by
        simpa only [GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply,
          koszulBichar_apply, ← negOnePow_smul_eq_negOnePowCast_smul,
          Int.negOnePow_def] using gradedTensor_one_tmul_mul_tmul_one_comm hb ha
    have h : u.toLinearMap = f.toLinearMap := by
      refine linearMap_ext fun a b ↦ ?_
      simp [u, f, GradedTensorProduct.tmul_one_mul_one_tmul, GradedTensorProduct.tmul]
    intro x y
    simpa only [← AlgHom.toLinearMap_apply, ← h, LinearEquiv.coe_toLinearMap] using map_mul f x y

@[simp] theorem equivGradedTensorProduct_toLinearEquiv :
    (equivGradedTensorProduct 𝒜 ℬ).toLinearEquiv =
      (ofLinearEquiv 𝒜 ℬ (koszulBichar R)).symm.trans (GradedTensorProduct.of R 𝒜 ℬ) := (rfl)

@[simp] theorem equivGradedTensorProduct_of (x : A ⊗[R] B) :
    equivGradedTensorProduct 𝒜 ℬ (of 𝒜 ℬ (koszulBichar R) x) = GradedTensorProduct.of R 𝒜 ℬ x := by
  simp only [equivGradedTensorProduct, AlgEquiv.ofLinearEquiv_apply, LinearEquiv.trans_apply,
    ofLinearEquiv_symm_apply, toTensorProduct_of]

-- The graded pure tensor is an abbreviation for this input. Prefer the direct tensor rule there.
@[simp low] theorem equivGradedTensorProduct_symm_of (x : A ⊗[R] B) :
    (equivGradedTensorProduct 𝒜 ℬ).symm (GradedTensorProduct.of R 𝒜 ℬ x) =
      of 𝒜 ℬ (koszulBichar R) x := by
  rw [AlgEquiv.symm_apply_eq, equivGradedTensorProduct_of]

@[simp] theorem equivGradedTensorProduct_tmul (a : A) (b : B) :
    equivGradedTensorProduct 𝒜 ℬ (tmul 𝒜 ℬ (koszulBichar R) a b) = a ᵍ⊗ₜ[R] b := by
  rw [← of_tmul, equivGradedTensorProduct_of, GradedTensorProduct.tmul]

@[simp] theorem equivGradedTensorProduct_symm_tmul (a : A) (b : B) :
    (equivGradedTensorProduct 𝒜 ℬ).symm (a ᵍ⊗ₜ[R] b) = tmul 𝒜 ℬ (koszulBichar R) a b := by
  rw [AlgEquiv.symm_apply_eq, equivGradedTensorProduct_tmul]

/-- The comparison identifies the total gradings. -/
@[simp↓] theorem equivGradedTensorProduct_mem_iff
    (x : BraidedTensorProduct R 𝒜 ℬ (koszulBichar R)) (n : ℤ) :
    equivGradedTensorProduct 𝒜 ℬ x ∈ gradedTensorGrading 𝒜 ℬ n ↔
      x ∈ grading 𝒜 ℬ (koszulBichar R) n := by
  rw [← of_toTensorProduct x, equivGradedTensorProduct_of,
    gradedTensor_of_mem_gradedTensorGrading_iff, of_mem_grading_iff]

/-- The inverse comparison also preserves each total degree. -/
@[simp↓] theorem equivGradedTensorProduct_symm_mem_iff (x : 𝒜 ᵍ⊗[R] ℬ) (n : ℤ) :
    (equivGradedTensorProduct 𝒜 ℬ).symm x ∈ grading 𝒜 ℬ (koszulBichar R) n ↔
      x ∈ gradedTensorGrading 𝒜 ℬ n := by
  rw [← equivGradedTensorProduct_mem_iff, AlgEquiv.apply_symm_apply]

/-- The identity on underlying tensors preserves total degree and the Koszul product. -/
noncomputable def toGradedTensorProduct :
    grading 𝒜 ℬ (koszulBichar R) →ₐᵍ[R] gradedTensorGrading 𝒜 ℬ where
  toAlgHom := (equivGradedTensorProduct 𝒜 ℬ).toAlgHom
  map_mem {n x} hx := (equivGradedTensorProduct_mem_iff 𝒜 ℬ x n).2 hx

@[simp] theorem toGradedTensorProduct_toAlgHom :
    (toGradedTensorProduct 𝒜 ℬ).toAlgHom = (equivGradedTensorProduct 𝒜 ℬ).toAlgHom := (rfl)

@[simp] theorem toGradedTensorProduct_apply (x : BraidedTensorProduct R 𝒜 ℬ (koszulBichar R)) :
    toGradedTensorProduct 𝒜 ℬ x = equivGradedTensorProduct 𝒜 ℬ x :=
  (equivGradedTensorProduct 𝒜 ℬ).toAlgHom_apply x

end TauCeti.BraidedTensorProduct
