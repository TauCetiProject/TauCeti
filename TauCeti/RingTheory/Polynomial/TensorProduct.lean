/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Polynomial evaluation on scalar-extended modules

Evaluation at `X = 1` sends the line `a + X • b` through constant tensors over `S[X]`
to `a + b` over `S`.
-/

public section

open TensorProduct

namespace Polynomial

/-- Evaluation at `X = 1` sends the line `a + X • b` through the constants `a, b ∈ S ⊗[A] M`,
viewed in `S[X] ⊗[A] M`, to `a + b`. -/
theorem rTensor_aeval_one_rTensor_C_add_X_smul {A S M : Type*} [CommSemiring A] [CommSemiring S]
    [Algebra A S] [AddCommMonoid M] [Module A M] (a b : S ⊗[A] M) :
    ((aeval (R := S) (1 : S)).restrictScalars A).toLinearMap.rTensor M
        ((IsScalarTower.toAlgHom A S S[X]).toLinearMap.rTensor M a +
          (X : S[X]) • (IsScalarTower.toAlgHom A S S[X]).toLinearMap.rTensor M b) = a + b := by
  have hc : ((aeval (R := S) (1 : S)).restrictScalars A).comp (IsScalarTower.toAlgHom A S S[X]) =
      AlgHom.id A S := by
    ext; simp
  simp only [map_add, AlgHom.rTensor_toLinearMap_apply_smul, ← LinearMap.rTensor_comp_apply,
    ← AlgHom.comp_toLinearMap, hc]
  simp

end Polynomial
