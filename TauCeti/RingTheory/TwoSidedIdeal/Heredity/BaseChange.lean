/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.RingTheory.TwoSidedIdeal.BaseChange
public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Basic
import TauCeti.Algebra.TensorProduct.Ideal.Mul
import TauCeti.RingTheory.TensorProduct.CentralBaseChange.Ideal

/-!
# Scalar extension of left heredity ideals

Let `K` be a flat `k`-algebra. If the radical quotient of `A` has zero Jacobson radical
after extension to `K`, a left heredity ideal of `A` extends to one of `K ⊗[k] A`.
Only the upper bound on the radical of the tensor product is needed, so the radical of
`A` need not be nilpotent.
-/

public section

open scoped TensorProduct

namespace TwoSidedIdeal

variable (k K : Type*) {A : Type*} [CommRing k] [Ring K] [Ring A]
  [Algebra k K] [Algebra k A]

/-- Flat extension of scalars preserves left heredity when the extended radical
quotient has zero Jacobson radical. -/
theorem IsLeftHeredity.map_includeRight [Module.Flat k K]
    {J : TwoSidedIdeal A} (h : J.IsLeftHeredity)
    (h₀ : Ring.jacobson (K ⊗[k] (A ⧸ Ring.jacobson A)) = ⊥) :
    (J.map (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A)).IsLeftHeredity where
  idempotent := by
    rw [asIdeal_map_includeRight, ← Ideal.rightTensorIdeal_mul, h.idempotent]
  projective := by
    have := h.projective
    have := Module.Projective.of_equiv' J.asIdealLinearEquiv
    have : Module.Projective (K ⊗[k] A)
        ↥(J.map (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A)).asIdeal := by
      rw [asIdeal_map_includeRight]
      exact Ideal.projective_rightTensorIdeal k K J.asIdeal
    exact Module.Projective.of_equiv' (asIdealLinearEquiv _).symm
  radical := by
    have hj : Ring.jacobson (K ⊗[k] A) ≤ Ideal.rightTensorIdeal k K (Ring.jacobson A) := by
      rw [← Ideal.ker_tensorProduct_map_id_quotient]
      let f := Algebra.TensorProduct.map (AlgHom.id k K) (Ideal.Quotient.mkₐ k (Ring.jacobson A))
      have : RingHomSurjective f.toRingHom :=
        ⟨Algebra.TensorProduct.map_surjective _ _ Function.surjective_id
          (Ideal.Quotient.mkₐ_surjective k _)⟩
      have hle := Ring.le_comap_jacobson f.toRingHom
      rw [h₀, ← RingHom.ker_eq_comap_bot] at hle
      exact hle
    rw [asIdeal_map_includeRight]
    apply bot_unique
    refine (Ideal.mul_mono_left (Ideal.mul_mono_right hj)).trans ?_
    rw [← Ideal.rightTensorIdeal_mul, ← Ideal.rightTensorIdeal_mul, h.radical,
      Ideal.rightTensorIdeal_def, Ideal.map_bot]

end TwoSidedIdeal
