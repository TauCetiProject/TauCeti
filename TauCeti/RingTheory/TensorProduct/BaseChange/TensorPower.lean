/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.TensorProduct.BaseChange

/-!
# Base change of tensor squares and tensor cubes

Let `S` be a commutative `R`-algebra. For an `R`-algebra `A`, the map `x ↦ 1 ⊗ x` from `A` to
`S ⊗[R] A` induces a map from `A ⊗[R] A` to the tensor square of `S ⊗[R] A` over `S`. It is
`Algebra.TensorProduct.baseChangeSquare`, a homomorphism of `R`-algebras. For an `R`-module `M`,
`TensorProduct.baseChangeCube` is the corresponding map from `M ⊗[R] (M ⊗[R] M)` to the tensor cube
of `S ⊗[R] M` over `S`.

## Main results

* `Algebra.TensorProduct.baseChangeSquare_eq_distribBaseChange`: `baseChangeSquare` agrees with
  Mathlib's `TensorProduct.AlgebraTensorModule.distribBaseChange` on `1 ⊗ t`.
* `Algebra.TensorProduct.baseChangeSquare_baseChangeTowerAlgEquiv`: `baseChangeSquare` is compatible
  with a tower `R → S → S'`.
* `TensorProduct.baseChangeCube_tmul`, `TensorProduct.baseChangeCube_assoc_tmul`: the values of
  `baseChangeCube` on `x ⊗ (y ⊗ z)` and on the reassociation of `(x ⊗ y) ⊗ z`, for tensors in place
  of `y ⊗ z` and `x ⊗ y`. The second is also given for the associators of algebras, in
  `TensorProduct.baseChangeCube_algebraAssoc_tmul`.
-/

public section

open scoped TensorProduct

namespace Algebra.TensorProduct

open TauCeti.Algebra.TensorProduct (baseChangeTensorAlgEquiv baseChangeTensorAlgEquiv_tmul
  baseChangeTensorAlgEquiv_toLinearEquiv baseChangeTowerAlgEquiv)

variable (R S A : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S] [Semiring A] [Algebra R A]

/-- The canonical map from `A ⊗[R] A` to the tensor square of `S ⊗[R] A` over `S`. It is the
restriction of `baseChangeTensorAlgEquiv` to the elements `1 ⊗ t`. -/
noncomputable def baseChangeSquare : A ⊗[R] A →ₐ[R] (S ⊗[R] A) ⊗[S] (S ⊗[R] A) :=
  ((baseChangeTensorAlgEquiv R S A A).toAlgHom.restrictScalars R).comp includeRight

variable {A}

/-- `baseChangeSquare` sends `x ⊗ y` to `(1 ⊗ x) ⊗ (1 ⊗ y)`. -/
@[simp]
theorem baseChangeSquare_tmul (x y : A) :
    baseChangeSquare R S A (x ⊗ₜ y) = ((1 : S) ⊗ₜ[R] x) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] y) :=
  baseChangeTensorAlgEquiv_tmul R S A A 1 x y

/-- `baseChangeSquare` is the base change of `A ⊗[R] A`, up to `distribBaseChange`. -/
theorem baseChangeSquare_eq_distribBaseChange (t : A ⊗[R] A) :
    baseChangeSquare R S A t =
      _root_.TensorProduct.AlgebraTensorModule.distribBaseChange R S A A (1 ⊗ₜ t) :=
  LinearEquiv.congr_fun (baseChangeTensorAlgEquiv_toLinearEquiv R S A A) (1 ⊗ₜ t)

/-- `baseChangeSquare` is compatible with a tower `R → S → S'`: the base change of
`baseChangeSquare R S A` to `S'` is `baseChangeSquare R S' A`, under the isomorphism
`S' ⊗[S] (S ⊗[R] A) ≃ S' ⊗[R] A` in both factors. -/
theorem baseChangeSquare_baseChangeTowerAlgEquiv (S' : Type*) [CommSemiring S'] [Algebra R S']
    [Algebra S S'] [IsScalarTower R S S'] (t : A ⊗[R] A) :
    map (baseChangeTowerAlgEquiv R S A S').toAlgHom (baseChangeTowerAlgEquiv R S A S').toAlgHom
      (tensorTensorTensorComm S S' S S' S' S' (S ⊗[R] A) (S ⊗[R] A)
        (((1 : S') ⊗ₜ[S'] (1 : S')) ⊗ₜ[S] baseChangeSquare R S A t)) =
      baseChangeSquare R S' A t := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]
  | tmul x y => simp

end Algebra.TensorProduct

namespace TensorProduct

variable (R S M : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S] [AddCommMonoid M]
  [Module R M]

/-- The canonical map from `M ⊗[R] (M ⊗[R] M)` to the tensor cube of `S ⊗[R] M` over `S`. -/
noncomputable def baseChangeCube :
    M ⊗[R] (M ⊗[R] M) →ₗ[R] (S ⊗[R] M) ⊗[S] ((S ⊗[R] M) ⊗[S] (S ⊗[R] M)) :=
  ((AlgebraTensorModule.congr (.refl S (S ⊗[R] M))
      (AlgebraTensorModule.distribBaseChange R S M M)).toLinearMap ∘ₗ
    (AlgebraTensorModule.distribBaseChange R S M (M ⊗[R] M)).toLinearMap).restrictScalars R ∘ₗ
      mk R S (M ⊗[R] (M ⊗[R] M)) 1

variable {M}

/-- `baseChangeCube` is the base change of the last two factors on `x ⊗ t`. -/
@[simp]
theorem baseChangeCube_tmul (x : M) (t : M ⊗[R] M) :
    baseChangeCube R S M (x ⊗ₜ t) =
      ((1 : S) ⊗ₜ[R] x) ⊗ₜ[S] AlgebraTensorModule.distribBaseChange R S M M (1 ⊗ₜ t) := by
  simp [baseChangeCube]

/-- `baseChangeCube` is compatible with the associators. -/
theorem baseChangeCube_assoc_tmul (t : M ⊗[R] M) (z : M) :
    baseChangeCube R S M (TensorProduct.assoc R M M M (t ⊗ₜ z)) =
      TensorProduct.assoc S _ _ _
        (AlgebraTensorModule.distribBaseChange R S M M (1 ⊗ₜ t) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] z)) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [add_tmul, tmul_add, map_add, hs, ht]
  | tmul x y => simp

/-- `baseChangeCube` is compatible with the associators of algebras. -/
theorem baseChangeCube_algebraAssoc_tmul {A : Type*} [Semiring A] [Algebra R A] (t : A ⊗[R] A)
    (z : A) :
    baseChangeCube R S A (Algebra.TensorProduct.assoc R R R A A A (t ⊗ₜ z)) =
      Algebra.TensorProduct.assoc S S S _ _ _
        (Algebra.TensorProduct.baseChangeSquare R S A t ⊗ₜ[S] ((1 : S) ⊗ₜ[R] z)) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [add_tmul, map_add, hs, ht]
  | tmul x y => simp

variable {S}

/-- Tensors with the same image in the base change have the same image under `baseChangeCube`. -/
theorem baseChangeCube_eq_of_one_tmul_eq {t u : M ⊗[R] (M ⊗[R] M)}
    (h : (1 : S) ⊗ₜ[R] t = 1 ⊗ₜ u) : baseChangeCube R S M t = baseChangeCube R S M u := by
  simp only [baseChangeCube, LinearMap.comp_apply, mk_apply, h]

end TensorProduct
