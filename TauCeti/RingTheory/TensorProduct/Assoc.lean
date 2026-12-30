/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps

import TauCeti.RingTheory.TensorProduct.Maps

/-!
# The associator of a tensor product of algebras on tensors with a unit

For `y ∈ A ⊗ B` and `c ∈ C`, the associator sends `y ⊗ c` to an element of `A ⊗ (B ⊗ C)` which is
not a pure tensor. It is computed here in terms of the map `id ⊗ includeLeft`, which inserts a unit
after the second factor of `y`. The case `c = 1` is the left-to-right form of
`TensorProduct.assoc_symm_map_id_includeLeft`.

For a module `M` instead of `C`, the associator `(A ⊗ B) ⊗ M ≃ A ⊗ (B ⊗ M)` is computed on the image
of `B ⊗ M` along `b ↦ 1 ⊗ b`, and followed by the multiplication of the first two factors. These
identities compare a coaction `S ⊗ M → S ⊗ (S ⊗ M)` with a descent datum given by an endomorphism of
`(S ⊗ S) ⊗ M`.

## Main results

* `Algebra.TensorProduct.assoc_tmul_one`: reassociating `y ⊗ 1` inserts a unit after the second
  factor of `y`.
* `Algebra.TensorProduct.assoc_tmul_eq_mul`: reassociating `y ⊗ c` moreover multiplies by
  `1 ⊗ (1 ⊗ c)`.
* `Algebra.TensorProduct.map_map_includeLeft`: a map on the third factor does not see an inserted
  unit.
* `TensorProduct.AlgebraTensorModule.assoc_apply`: the associator which is linear over an algebra
  acting on the first factor is the usual associator as a function.
* `TensorProduct.assoc_rTensor_includeRight`: the associator sends the image of `x ∈ B ⊗ M` along
  `b ↦ 1 ⊗ b` to `1 ⊗ x`.
* `TensorProduct.liftBaseChange_id_assoc`: the associator followed by the action map
  `s ⊗ x ↦ s • x` is the multiplication of the first two factors.
-/

public section

open scoped TensorProduct

namespace Algebra.TensorProduct

section AssocTower

variable {R S T A B C : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [CommSemiring T]
  [Algebra R T] [Algebra S T] [Semiring A] [Algebra R A] [Algebra S A]
  [Algebra T A] [IsScalarTower R S A] [IsScalarTower R T A] [IsScalarTower S T A] [Semiring B]
  [Algebra R B] [Algebra S B] [IsScalarTower R S B] [Semiring C] [Algebra R C]

/-- Reassociating `y ⊗ 1` inserts a unit after the second factor of `y`. This is the form of
`TensorProduct.assoc_symm_map_id_includeLeft` that rewrites from left to right parentheses. -/
theorem assoc_tmul_one (y : A ⊗[S] B) :
    Algebra.TensorProduct.assoc R S T A B C (y ⊗ₜ 1) =
      map (AlgHom.id T A) (includeLeft : B →ₐ[S] B ⊗[R] C) y :=
  ((AlgEquiv.symm_apply_eq _).mp (TensorProduct.assoc_symm_map_id_includeLeft y)).symm

/-- Reassociating `y ⊗ c` inserts a unit after the second factor of `y` and multiplies by
`1 ⊗ (1 ⊗ c)`. -/
theorem assoc_tmul_eq_mul (y : A ⊗[S] B) (c : C) :
    Algebra.TensorProduct.assoc R S T A B C (y ⊗ₜ c) =
      (1 ⊗ₜ (1 ⊗ₜ c)) * map (AlgHom.id T A) (includeLeft : B →ₐ[S] B ⊗[R] C) y := by
  have h := map_mul (Algebra.TensorProduct.assoc R S T A B C) ((1 ⊗ₜ 1) ⊗ₜ c) (y ⊗ₜ 1)
  rwa [tmul_mul_tmul, ← Algebra.TensorProduct.one_def, one_mul, mul_one,
    Algebra.TensorProduct.one_def, assoc_tmul, assoc_tmul_one] at h

end AssocTower

/-- Mapping the third factor after inserting a unit there only inserts a unit: `f ⊗ (id ⊗ g)`
sends `a ⊗ (b ⊗ 1)` to `f a ⊗ (b ⊗ 1)`. -/
theorem map_map_includeLeft {R A B C D E : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] [Semiring C] [Algebra R C] [Semiring D] [Algebra R D]
    [Semiring E] [Algebra R E] (f : A →ₐ[R] D) (g : C →ₐ[R] E) (x : A ⊗[R] B) :
    map f (map (AlgHom.id R B) g) (map (AlgHom.id R A) (includeLeft : B →ₐ[R] B ⊗[R] C) x) =
      map f (includeLeft : B →ₐ[R] B ⊗[R] E) x := by
  rw [← AlgHom.comp_apply, ← map_comp, AlgHom.comp_id, map_comp_includeLeft, AlgHom.comp_id]

end Algebra.TensorProduct

namespace TensorProduct

/-- The associator which is linear over an algebra `B` acting on the first factor is, as a function,
the usual associator. The case `B = R` is Mathlib's
`TensorProduct.AlgebraTensorModule.assoc_eq`. -/
theorem AlgebraTensorModule.assoc_apply {R B M P Q : Type*} [CommSemiring R] [Semiring B]
    [Algebra R B] [AddCommMonoid M] [Module R M] [Module B M] [IsScalarTower R B M]
    [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q] (x : (M ⊗[R] P) ⊗[R] Q) :
    AlgebraTensorModule.assoc R R B M P Q x = TensorProduct.assoc R M P Q x := by
  induction x with
  | tmul x q =>
    induction x with
    | tmul m p => simp
    | add x y hx hy => rw [add_tmul, map_add, map_add, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable {R : Type*} (A : Type*) {B S M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [Semiring B] [Algebra R B] [CommSemiring S] [Algebra R S] [AddCommMonoid M] [Module R M]

open Algebra.TensorProduct (includeRight lmul')

/-- The associator sends the image of `x ∈ B ⊗ M` along `b ↦ 1 ⊗ b` to `1 ⊗ x`. -/
theorem assoc_rTensor_includeRight (x : B ⊗[R] M) :
    TensorProduct.assoc R A B M
      ((includeRight : B →ₐ[R] A ⊗[R] B).toLinearMap.rTensor M x) = 1 ⊗ₜ x := by
  induction x with
  | tmul b m => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, tmul_add]

/-- The associator followed by the action map `s ⊗ x ↦ s • x` is the multiplication of the first two
factors. -/
theorem liftBaseChange_id_assoc (x : (S ⊗[R] S) ⊗[R] M) :
    LinearMap.id.liftBaseChange S (TensorProduct.assoc R S S M x) =
      (lmul' (S := S) R).toLinearMap.rTensor M x := by
  induction x with
  | tmul x m =>
    induction x with
    | tmul s t => simp [smul_tmul']
    | add x y hx hy => rw [add_tmul]; simp only [map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

end TensorProduct
