/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.RingTheory.TensorProduct.LiftEquiv

/-!
# Conjugation and real tensor evaluation

Extending a complex-valued ring homomorphism from a rational algebra to its real scalar
extension commutes with complex conjugation.
-/

public section

open scoped TensorProduct ComplexConjugate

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
