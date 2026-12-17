/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tensor products across a tower of scalar extensions

The comparison equivalence inserts a scalar extension into one factor. On pure tensors,
the forward map inserts a unit and the inverse moves the middle scalar to the last factor.
The comparison is natural in the last factor.
-/

public section

open scoped TensorProduct

namespace Algebra.TensorProduct

section ScalarTower

variable (R S A T : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S] [Semiring A]
    [Algebra R A] [Semiring T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- Insert an intermediate scalar extension into the second factor.
The outside algebras need not be commutative. -/
noncomputable def insertBaseChange : T ⊗[R] A ≃ₐ[S] T ⊗[S] (S ⊗[R] A) :=
  algEquivOfLinearEquivTensorProduct
    (_root_.TensorProduct.AlgebraTensorModule.cancelBaseChange R S S T A).symm
    (fun _ _ _ _ ↦ by simp) (by
      rw [_root_.TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul]
      rfl)

variable {R S A T}

/-- On pure tensors insertion places a unit in the middle factor. -/
@[simp]
theorem insertBaseChange_tmul (t : T) (a : A) :
    insertBaseChange R S A T (t ⊗ₜ[R] a) = t ⊗ₜ[S] ((1 : S) ⊗ₜ[R] a) :=
  _root_.TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul R S S t a

variable (R S A T)

/-- Extending scalars in the first factor and then tensoring over the intermediate
ring agrees with tensoring directly over the base ring. -/
noncomputable def baseChangeTensorEquiv : A ⊗[R] T ≃ₐ[R] (S ⊗[R] A) ⊗[S] T :=
  (Algebra.TensorProduct.comm R A T).trans <|
    ((insertBaseChange R S A T).trans (Algebra.TensorProduct.comm S T (S ⊗[R] A))).restrictScalars R

variable {R S A T}

/-- On pure tensors the intermediate scalar is one. -/
@[simp]
theorem baseChangeTensorEquiv_tmul (a : A) (t : T) :
    baseChangeTensorEquiv R S A T (a ⊗ₜ[R] t) = ((1 : S) ⊗ₜ[R] a) ⊗ₜ[S] t := by
  simp [baseChangeTensorEquiv]

/-- The inverse moves the middle scalar to the last tensor factor. -/
@[simp]
theorem baseChangeTensorEquiv_symm_tmul (s : S) (a : A) (t : T) :
    (baseChangeTensorEquiv R S A T).symm ((s ⊗ₜ[R] a) ⊗ₜ[S] t) = a ⊗ₜ[R] (s • t) := by
  apply (baseChangeTensorEquiv R S A T).injective
  rw [AlgEquiv.apply_symm_apply, baseChangeTensorEquiv_tmul,
    ← _root_.TensorProduct.smul_tmul, _root_.TensorProduct.smul_tmul', smul_eq_mul, mul_one]

variable {U : Type*} [Semiring U] [Algebra R U] [Algebra S U] [IsScalarTower R S U]

/-- Insertion of intermediate scalars commutes with maps in the final algebra. -/
theorem baseChangeTensorEquiv_map (g : T →ₐ[S] U) (x : A ⊗[R] T) :
    baseChangeTensorEquiv R S A U (map (AlgHom.id R A) (g.restrictScalars R) x) =
      map (AlgHom.id S (S ⊗[R] A)) g (baseChangeTensorEquiv R S A T x) := by
  induction x using _root_.TensorProduct.inductionOn with
  | tmul a t => simp
  | add x y hx hy => simp only [map_add, hx, hy]

end ScalarTower

end Algebra.TensorProduct
