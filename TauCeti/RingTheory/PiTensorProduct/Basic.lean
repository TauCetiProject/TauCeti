/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.PiTensorProduct

/-!
# Basic algebra identities for indexed tensor products

When each `A i` is a non-unital non-associative semiring and an `R`-module whose scalar action
forms a scalar tower with, and commutes with, its multiplication, the factorwise multiplication of
`⨂[R] i, A i` has the same two properties (`PiTensorProduct.isScalarTower_right`,
`PiTensorProduct.smulCommClass_right`). So `LinearMap.mulLeft` and `LinearMap.mulRight` are
available on the tensor product without an algebra structure on the factors.

For a family of `R`-algebras `A i` over a commutative semiring `R`, the algebra multiplication on
the indexed tensor product `⨂[R] i, A i` acts factorwise on pure tensors
(`PiTensorProduct.tprod_mul_tprod`), so it coincides with the bilinear map
`PiTensorProduct.map₂ (fun i ↦ LinearMap.mul R (A i))` obtained by applying factorwise
multiplication (`PiTensorProduct.map₂_mul`). No commutativity of the factors or finiteness of the
index type is required.

## Main results

* `PiTensorProduct.isScalarTower_right`, `PiTensorProduct.smulCommClass_right`: the factorwise
  multiplication of `⨂[R] i, A i` is compatible with scalar multiplication by `R`.
* `PiTensorProduct.map₂_mul`: `PiTensorProduct.map₂ (fun i ↦ LinearMap.mul R (A i))` equals
  `LinearMap.mul R (⨂[R] i, A i)`.
* `PiTensorProduct.iSup_range_singleAlgHom_eq_top`: the factor inclusions generate a finite
  tensor product of algebras.
-/

public section

open scoped TensorProduct

namespace PiTensorProduct

variable {R : Type*} [CommSemiring R]

section NonUnitalNonAssocSemiring

variable {ι : Type*} {A : ι → Type*} [∀ i, NonUnitalNonAssocSemiring (A i)]
  [∀ i, Module R (A i)] [∀ i, SMulCommClass R (A i) (A i)] [∀ i, IsScalarTower R (A i) (A i)]

/-- Scalar multiplication by `R` forms a scalar tower with the factorwise multiplication of an
indexed tensor product, since that multiplication is `R`-linear in its left argument. -/
instance isScalarTower_right : IsScalarTower R (⨂[R] i, A i) (⨂[R] i, A i) where
  smul_assoc r x y := by
    simpa only [smul_eq_mul, mul_def] using LinearMap.map_smul₂ mul r x y

/-- Scalar multiplication by `R` commutes with the factorwise multiplication of an indexed tensor
product, since that multiplication is `R`-linear in its right argument. -/
instance smulCommClass_right : SMulCommClass R (⨂[R] i, A i) (⨂[R] i, A i) where
  smul_comm r x y := by
    simpa only [smul_eq_mul, mul_def] using (map_smul (mul x) r y).symm

end NonUnitalNonAssocSemiring

/-- Applying algebra multiplication in every factor via `PiTensorProduct.map₂` is the
multiplication of the indexed tensor product of algebras. -/
@[simp]
theorem map₂_mul {ι : Type*} {A : ι → Type*} [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] :
    PiTensorProduct.map₂ (fun i ↦ LinearMap.mul R (A i)) = LinearMap.mul R (⨂[R] i, A i) := by
  ext x y
  simp [map₂_tprod_tprod, tprod_mul_tprod, Pi.mul_def]

section Generation

variable {I : Type*} {A : I → Type*}
  [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]

/-- The factor inclusions generate the tensor product of a finite family of algebras. -/
theorem iSup_range_singleAlgHom_eq_top [Finite I] [DecidableEq I] :
    (⨆ i, (singleAlgHom (R := R) (A := A) i).range) = ⊤ := by
  let := Fintype.ofFinite I
  apply top_unique
  intro x hx
  clear hx
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    refine Subalgebra.smul_mem _ ?_ r
    have h := tprod_noncommProd (R := R) Finset.univ (fun i ↦ Pi.mulSingle i (a i))
      (fun i _ j _ _ ↦ Pi.mulSingle_apply_commute a i j)
    rw [Finset.noncommProd_mulSingle] at h
    rw [h]
    exact Submonoid.noncommProd_mem _ _ _ _ fun i _ ↦
      le_iSup (fun j ↦ (singleAlgHom (R := R) (A := A) j).range) i ⟨a i, rfl⟩
  | add x y hx hy => exact Subalgebra.add_mem _ hx hy

end Generation

end PiTensorProduct
