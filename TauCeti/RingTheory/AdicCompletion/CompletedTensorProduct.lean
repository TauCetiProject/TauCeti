/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Completed tensor products of algebras

For an ideal `J` of `A` and `A`-algebras `B` and `C`, the *completed tensor product* is the adic
completion of the ring `B ⊗[A] C` along the extension of `J`. It is an abbreviation, so the ring and
algebra structures, and the API of `AdicCompletion`, apply to it.

`TauCeti.RingTheory.AdicCompletion.TensorProduct` treats a different construction: the base change
`AdicCompletion I R ⊗[R] M` of a module, compared with the completion of `M`.

## Main definitions

* `Ideal.CompletedTensorProduct`: the `J`-adic completion of `B ⊗[A] C`.

## Main results

* `Ideal.algebraMap_completedTensorProduct_left`: its structure map over `B` is `b ↦ b ⊗ 1`.
-/

public section

open scoped TensorProduct

namespace Ideal

variable {A : Type*} [CommRing A]

/-- The completed tensor product of two `A`-algebras: the completion of `B ⊗[A] C` along the
extension of the ideal `J` of `A`. -/
abbrev CompletedTensorProduct (J : Ideal A) (B C : Type*) [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] :=
  AdicCompletion (J.map (algebraMap A (B ⊗[A] C))) (B ⊗[A] C)

/-- The structure map from `B` to the completed tensor product factors through `b ↦ b ⊗ 1`. -/
theorem algebraMap_completedTensorProduct_left (J : Ideal A) (B C : Type*) [CommRing B]
    [CommRing C] [Algebra A B] [Algebra A C] :
    algebraMap B (J.CompletedTensorProduct B C) =
      (algebraMap (B ⊗[A] C) (J.CompletedTensorProduct B C)).comp
        Algebra.TensorProduct.includeLeftRingHom := by
  ext b
  rw [IsScalarTower.algebraMap_apply B (B ⊗[A] C), Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self_apply, RingHom.comp_apply,
    Algebra.TensorProduct.includeLeftRingHom_apply]

end Ideal
