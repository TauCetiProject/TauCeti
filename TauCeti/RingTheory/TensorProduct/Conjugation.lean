/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.TensorProduct.LiftEquiv

/-!
# Conjugation and real tensor evaluation

Extending a complex-valued ring homomorphism from a rational algebra to its real scalar
extension commutes with complex conjugation. The extension `1 ⊗ σ` of an involution `σ` of an
algebra to a scalar extension of the algebra is again an involution.
-/

public section

open scoped TensorProduct ComplexConjugate

/-- The scalar extension `1 ⊗ σ` of an involutive algebra endomorphism `σ` is involutive. -/
theorem Algebra.TensorProduct.involutive_lTensor {R S A B : Type*} [CommSemiring R]
    [CommSemiring S] [Algebra R S] [Semiring A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]
    [Semiring B] [Algebra R B] {σ : B →ₐ[R] B} (hσ : Function.Involutive σ) :
    Function.Involutive (Algebra.TensorProduct.lTensor (S := S) A σ) := fun x ↦ by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [hσ b]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Evaluating a real tensor at the conjugate ring homomorphism conjugates its value. -/
theorem RingHom.liftEquiv_star_toRatAlgHom_apply {E : Type*} [Ring E] [Algebra ℚ E]
    (φ : E →+* ℂ) (x : ℝ ⊗[ℚ] E) :
    AlgHom.liftEquiv ℚ ℝ E ℂ (star φ).toRatAlgHom x =
      conj (AlgHom.liftEquiv ℚ ℝ E ℂ φ.toRatAlgHom x) := by
  have h : (Complex.conjAe.toAlgHom.restrictScalars ℚ).comp φ.toRatAlgHom =
      (star φ).toRatAlgHom := by
    ext a
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom,
      Complex.conjAe_coe, RingHom.toRatAlgHom_apply, RingHom.star_def, RingHom.comp_apply]
  simpa only [h, Algebra.TensorProduct.rTensor, Algebra.TensorProduct.map_id, AlgHom.id_apply,
    AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom, Complex.conjAe_coe] using
    φ.toRatAlgHom.liftEquiv_rTensor_apply (AlgHom.id ℚ ℝ)
      (Complex.conjAe.toAlgHom.restrictScalars ℚ) Complex.conjAe.toAlgHom.commutes x
