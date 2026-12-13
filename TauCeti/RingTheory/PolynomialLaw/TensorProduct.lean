/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Homogeneous
public import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Pointwise tensor products of polynomial laws

Two laws on a common module can be tensored pointwise after each scalar extension.
Homogeneous laws of degrees `a` and `b` give a law of degree `a + b`. In particular,
the tensor product of the universal divided-power laws represents the homogeneous
diagonal coproduct.
-/

public noncomputable section

open TensorProduct TensorProduct.AlgebraTensorModule

universe u

namespace PolynomialLaw

variable {R : Type u} [CommSemiring R] {M N P N' P' : Type*}
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P] [AddCommMonoid N'] [Module R N']
  [AddCommMonoid P'] [Module R P']

/-- Tensor two laws on the same source, evaluating them on the same input over every scalar
algebra. -/
def tmul (f : M →ₚₗ[R] N) (g : M →ₚₗ[R] P) : M →ₚₗ[R] N ⊗[R] P where
  toFun' S _ _ x := (distribBaseChange R S N P).symm (f.toFun' S x ⊗ₜ[S] g.toFun' S x)
  isCompat' φ := funext fun x ↦ by
    simp only [Function.comp_apply, ← isCompat_apply']
    exact (AlgHom.distribBaseChange_symm_rTensor_tmul φ _ _).symm

/-- After scalar extension, the tensor product evaluates to the tensor of the two values under
the scalar-extension comparison. -/
@[simp]
theorem tmul_toFun (f : M →ₚₗ[R] N) (g : M →ₚₗ[R] P) (S : Type*) [CommSemiring S]
    [Algebra R S] (x : S ⊗[R] M) :
    (f.tmul g).toFun S x =
      (distribBaseChange R S N P).symm (f.toFun S x ⊗ₜ[S] g.toFun S x) := by
  obtain ⟨A, φ, y, rfl⟩ := PolynomialLaw.exists_lift x
  simp only [← isCompat_apply, ← toFun'_eq_toFun]
  exact (AlgHom.distribBaseChange_symm_rTensor_tmul φ _ _).symm

/-- The ground map evaluates to the pure tensor of the two ground values. -/
@[simp]
theorem ground_tmul (f : M →ₚₗ[R] N) (g : M →ₚₗ[R] P) (x : M) :
    (f.tmul g).ground x = f.ground x ⊗ₜ[R] g.ground x := by
  rw [ground_apply, toFun'_eq_toFun, tmul_toFun, ← one_tmul_ground, ← one_tmul_ground]
  simp

/-- The pointwise tensor product adds the degrees of homogeneity. -/
theorem IsHomogeneousOfDegree.tmul {f : M →ₚₗ[R] N} {g : M →ₚₗ[R] P} {a b : ℕ}
    (hf : f.IsHomogeneousOfDegree a) (hg : g.IsHomogeneousOfDegree b) :
    (f.tmul g).IsHomogeneousOfDegree (a + b) :=
  isHomogeneousOfDegree_iff.mpr fun S _ _ s x ↦ by
    simp only [toFun'_eq_toFun, tmul_toFun, hf.toFun_smul, hg.toFun_smul,
      smul_tmul_smul, ← pow_add, map_smul]

variable {L : Type*} [AddCommMonoid L] [Module R L]

/-- Precomposition acts on both factors of the pointwise tensor product. -/
@[simp]
theorem tmul_comp (f : M →ₚₗ[R] N) (g : M →ₚₗ[R] P) (h : L →ₚₗ[R] M) :
    (f.tmul g).comp h = (f.comp h).tmul (g.comp h) := by
  ext S _ _ x
  simp only [toFun'_eq_toFun, toFun_comp_apply, tmul_toFun]

/-- Postcomposing a pointwise tensor product by a tensor of linear maps postcomposes its
factors separately. -/
@[simp]
theorem toPolynomialLaw_map_comp_tmul (f : M →ₚₗ[R] N) (g : M →ₚₗ[R] P)
    (v : N →ₗ[R] N') (w : P →ₗ[R] P') :
    (TensorProduct.map v w).toPolynomialLaw.comp (f.tmul g) =
      (v.toPolynomialLaw.comp f).tmul (w.toPolynomialLaw.comp g) := by
  ext S _ _ x
  simp only [toFun'_eq_toFun, toFun_comp_apply, LinearMap.toPolynomialLaw_toFun, tmul_toFun]
  exact (distribBaseChange_symm_baseChange_tmul_baseChange v w _ _).symm

end PolynomialLaw
