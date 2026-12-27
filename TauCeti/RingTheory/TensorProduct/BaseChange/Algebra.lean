/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-!
# Base change of an algebra tower

Let `F` be a commutative semiring, `C → k` a map of commutative `F`-algebras and `R` a commutative
`F`-algebra. Then `k ⊗_F R` is a `C ⊗_F R`-algebra through `algebraMap C k ⊗ id`
(`TauCeti.baseChangeTensorAlgebra`), and as such it is the base change `(C ⊗_F R) ⊗_C k` of `k`
along `C → C ⊗_F R` (`TauCeti.isPushout_baseChangeTensorAlgebra`). So a basis `κ` of `k` over
`C` gives, through Mathlib's `IsBaseChange.basis`, the basis `κ_i ⊗ 1` of `k ⊗_F R` over
`C ⊗_F R`, in which multiplication by `x ⊗ r` has the matrix of multiplication by `x` in `κ`, with
entries tensored with `r`.

## Main definitions

* `TauCeti.baseChangeTensorAlgebra F C k R`: the `C ⊗_F R`-algebra structure on `k ⊗_F R` given by
  `algebraMap C k ⊗ id`.

## Main results

* `TauCeti.isPushout_baseChangeTensorAlgebra`: `k ⊗_F R` is the pushout of `C ⊗_F R` and `k`
  over `C`.
* `TauCeti.free_baseChangeTensorAlgebra`: if `k` is free over `C`, then `k ⊗_F R` is free over
  `C ⊗_F R`.
* `TauCeti.isScalarTower_baseChangeTensorAlgebra_tensorProduct`: compatibility in a tower `l/k/C`.
* `TauCeti.leftMulMatrix_baseChangeTensorAlgebra_basis_tmul`: the matrix of multiplication by
  `x ⊗ r` in `κ_i ⊗ 1`.
-/

public section

open scoped TensorProduct

namespace TauCeti

section CommSemiring

variable (F C k R : Type*) [CommSemiring F] [CommSemiring C] [CommSemiring k] [CommSemiring R]
  [Algebra F C] [Algebra F k] [Algebra C k] [IsScalarTower F C k] [Algebra F R]

/-- The `C ⊗_F R`-algebra structure on `k ⊗_F R` given by `algebraMap C k ⊗ id`. -/
@[instance_reducible]
noncomputable def baseChangeTensorAlgebra : Algebra (C ⊗[F] R) (k ⊗[F] R) :=
  (Algebra.TensorProduct.map (IsScalarTower.toAlgHom F C k) (AlgHom.id F R)).toRingHom.toAlgebra

attribute [local instance] baseChangeTensorAlgebra

variable {F C k R}

/-- The algebra map of `TauCeti.baseChangeTensorAlgebra` is `algebraMap C k ⊗ id`. -/
theorem algebraMap_baseChangeTensorAlgebra :
    algebraMap (C ⊗[F] R) (k ⊗[F] R) =
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom F C k) (AlgHom.id F R)).toRingHom :=
  (rfl)

@[simp]
theorem algebraMap_baseChangeTensorAlgebra_tmul (c : C) (r : R) :
    algebraMap (C ⊗[F] R) (k ⊗[F] R) (c ⊗ₜ r) = algebraMap C k c ⊗ₜ r :=
  (rfl)

/-- `C → C ⊗_F R → k ⊗_F R` is `C → k → k ⊗_F R`. -/
theorem isScalarTower_baseChangeTensorAlgebra : IsScalarTower C (C ⊗[F] R) (k ⊗[F] R) :=
  .of_algebraMap_eq fun c ↦ by simp [Algebra.TensorProduct.algebraMap_apply]

attribute [local instance] isScalarTower_baseChangeTensorAlgebra

/-- `k ⊗_F R` is the base change `(C ⊗_F R) ⊗_C k` of `k` along `C → C ⊗_F R`. -/
theorem isPushout_baseChangeTensorAlgebra : Algebra.IsPushout C (C ⊗[F] R) k (k ⊗[F] R) :=
  (Algebra.IsPushout.tensorProduct_tensorProduct F R C k (by ext; simp)).symm

/-- If `k` is free over `C`, then `k ⊗_F R` is free over `C ⊗_F R`. -/
theorem free_baseChangeTensorAlgebra [Module.Free C k] : Module.Free (C ⊗[F] R) (k ⊗[F] R) :=
  .of_basis (isPushout_baseChangeTensorAlgebra.out.basis (Module.Free.chooseBasis C k))

/-- In a tower `l/k/C/F`, the algebra structures of `k ⊗_F R` over `C ⊗_F R` and of `l ⊗_F R` over
`C ⊗_F R` and `k ⊗_F R` form a tower. -/
theorem isScalarTower_baseChangeTensorAlgebra_tensorProduct {l : Type*} [CommSemiring l]
    [Algebra F l] [Algebra C l] [Algebra k l] [IsScalarTower F C l] [IsScalarTower F k l]
    [IsScalarTower C k l] : IsScalarTower (C ⊗[F] R) (k ⊗[F] R) (l ⊗[F] R) :=
  .of_algebraMap_eq fun x ↦ by
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c r => simp [← IsScalarTower.algebraMap_apply]

/-- In the basis `κ_i ⊗ 1` of `k ⊗_F R` over `C ⊗_F R` obtained by base change of a basis `κ` of
`k` over `C`, multiplication by `x ⊗ r` has the matrix of multiplication by `x` in `κ`, with
entries tensored with `r`. -/
theorem leftMulMatrix_baseChangeTensorAlgebra_basis_tmul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : Module.Basis ι C k) (x : k) (r : R) (i j : ι) :
    Algebra.leftMulMatrix ((isPushout_baseChangeTensorAlgebra (F := F) (R := R)).out.basis κ)
      (x ⊗ₜ r) i j = Algebra.leftMulMatrix κ x i j ⊗ₜ r := by
  have h := (isPushout_baseChangeTensorAlgebra (F := F) (C := C) (k := k) (R := R)).out
  -- `y ⊗ r = (1 ⊗ r) • (y ⊗ 1)`, and `y ⊗ 1` has coordinates `κ.repr y i ⊗ 1`.
  have hrepr (y : k) : (h.basis κ).repr (y ⊗ₜ r) i = κ.repr y i ⊗ₜ r := by
    have := h.basis_repr_comp_apply κ y i
    simp only [AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom',
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
    rw [show y ⊗ₜ[F] r = (1 ⊗ₜ[F] r : C ⊗[F] R) • (y ⊗ₜ[F] (1 : R)) by
      simp [Algebra.smul_def], map_smul, smul_apply, this, smul_eq_mul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  simp [Algebra.leftMulMatrix_eq_repr_mul, IsBaseChange.basis_apply, hrepr]

end CommSemiring

end TauCeti
