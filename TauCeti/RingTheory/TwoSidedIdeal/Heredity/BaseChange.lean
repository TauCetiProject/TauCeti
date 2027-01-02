/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.RingTheory.TwoSidedIdeal.BaseChange
public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Basic
import TauCeti.Algebra.TensorProduct.Ideal.Projective
import TauCeti.RingTheory.Jacobson.BaseChange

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
    have hj := TauCeti.jacobson_tensorProduct_le_rightTensorIdeal K h₀
    rw [asIdeal_map_includeRight]
    apply bot_unique
    refine (Ideal.mul_mono_left (Ideal.mul_mono_right hj)).trans ?_
    rw [← Ideal.rightTensorIdeal_mul, ← Ideal.rightTensorIdeal_mul, h.radical,
      Ideal.rightTensorIdeal_bot]

end TwoSidedIdeal
