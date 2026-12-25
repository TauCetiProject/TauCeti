/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Grading

/-!
# Braided antimultiplicative maps and the braided tensor square

Let `A` be a graded algebra, `χ` a bicharacter, and `S : A → A` a linear map with
`S (x y) = χ(|x|, |y|) S y S x` on homogeneous elements, as for the antipode of a braided Hopf
algebra. This file describes the linear maps `m (S ⊗ id)` and `m (id ⊗ S)` from `A ⊗_χ A` to `A` on
the product of a homogeneous element with a pure tensor, where `m` is the multiplication of `A`.

## Main results

* `lift_mul_rTensor_mul_tmul_of_mem`: the value of `m (S ⊗ id)` at `z * (a ⊗ b)`.
* `lift_mul_lTensor_tmul_mul_of_mem`: the value of `m (id ⊗ S)` at `(a ⊗ b) * z`.
* `lift_mul_rTensor_mem`, `lift_mul_lTensor_mem`: if `S` preserves the degrees, then both maps send
  total degree `g` to degree `g`.
-/

public section

open scoped TensorProduct

namespace TauCeti.BraidedTensorProduct

variable {R G A : Type*} [CommSemiring R] [AddCommMonoid G] [DecidableEq G] [Semiring A]
  [Algebra R A] {𝒜 : G → Submodule R A} [GradedAlgebra 𝒜] {χ : AddChar G (AddChar G R)}
  {S : A →ₗ[R] A}

local notation "m" => TensorProduct.lift (LinearMap.mul R A)

section Mul

variable (hS : ∀ ⦃g h x y⦄, x ∈ 𝒜 g → y ∈ 𝒜 h → S (x * y) = χ g h • (S y * S x))

include hS in
/-- Let `S (x y) = χ(|x|, |y|) S y S x` on homogeneous elements. For `z` of total degree `g` and `a`
of degree `h`, the value of `m (S ⊗ id)` at `z * (a ⊗ b)` is `χ(g, h) S a w b`, where `w` is its
value at `z`. -/
theorem lift_mul_rTensor_mul_tmul_of_mem {g h : G} {z : BraidedTensorProduct R 𝒜 𝒜 χ}
    (hz : z ∈ grading 𝒜 𝒜 χ g) {a : A} (ha : a ∈ 𝒜 h) (b : A) :
    m (S.rTensor A (z * tmul 𝒜 𝒜 χ a b).toTensorProduct) =
      χ g h • (S a * m (S.rTensor A z.toTensorProduct) * b) := by
  refine grading_induction hz (fun i j hij x hx y hy ↦ ?_) (by simp) fun y z hy hz ↦ ?_
  · rw [tmul_mul_tmul_of_mem 𝒜 𝒜 χ _ hy ha, ← hij, AddChar.map_add_eq_mul, mul_apply]
    simp [hS hx ha, mul_assoc, smul_smul, mul_comm]
  · simp [add_mul, mul_add, hy, hz]

include hS in
/-- Let `S (x y) = χ(|x|, |y|) S y S x` on homogeneous elements. For `z` of total degree `g` and `b`
of degree `h`, the value of `m (id ⊗ S)` at `(a ⊗ b) * z` is `χ(h, g) a w S b`, where `w` is its
value at `z`. -/
theorem lift_mul_lTensor_tmul_mul_of_mem {g h : G} {z : BraidedTensorProduct R 𝒜 𝒜 χ}
    (hz : z ∈ grading 𝒜 𝒜 χ g) (a : A) {b : A} (hb : b ∈ 𝒜 h) :
    m (S.lTensor A (tmul 𝒜 𝒜 χ a b * z).toTensorProduct) =
      χ h g • (a * m (S.lTensor A z.toTensorProduct) * S b) := by
  refine grading_induction hz (fun i j hij x hx y hy ↦ ?_) (by simp) fun y z hy hz ↦ ?_
  · rw [tmul_mul_tmul_of_mem 𝒜 𝒜 χ _ hb hx, ← hij, AddChar.map_add_eq_mul]
    simp [hS hb hy, mul_assoc, smul_smul]
  · simp [add_mul, mul_add, hy, hz]

end Mul

section Degree

variable (hdeg : ∀ ⦃g x⦄, x ∈ 𝒜 g → S x ∈ 𝒜 g)

include hdeg in
/-- If `S` preserves the degrees, then `m (S ⊗ id)` sends total degree `g` to degree `g`. -/
theorem lift_mul_rTensor_mem {g : G} {z : BraidedTensorProduct R 𝒜 𝒜 χ}
    (hz : z ∈ grading 𝒜 𝒜 χ g) : m (S.rTensor A z.toTensorProduct) ∈ 𝒜 g := by
  refine grading_induction hz (fun i j hij x hx y hy ↦ ?_) (by simp) fun y z hy hz ↦ ?_
  · simpa [← hij] using SetLike.mul_mem_graded (hdeg hx) hy
  · simpa using add_mem hy hz

include hdeg in
/-- If `S` preserves the degrees, then `m (id ⊗ S)` sends total degree `g` to degree `g`. -/
theorem lift_mul_lTensor_mem {g : G} {z : BraidedTensorProduct R 𝒜 𝒜 χ}
    (hz : z ∈ grading 𝒜 𝒜 χ g) : m (S.lTensor A z.toTensorProduct) ∈ 𝒜 g := by
  refine grading_induction hz (fun i j hij x hx y hy ↦ ?_) (by simp) fun y z hy hz ↦ ?_
  · simpa [← hij] using SetLike.mul_mem_graded hx (hdeg hy)
  · simpa using add_mem hy hz

end Degree

end TauCeti.BraidedTensorProduct
