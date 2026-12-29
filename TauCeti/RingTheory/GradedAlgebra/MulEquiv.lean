/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GradedMonoid
public import Mathlib.LinearAlgebra.TensorProduct.Submodule
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Multiplication of the pieces of a graded algebra

Let `A` be an algebra over `R`, graded by an additive type `G`, with graded pieces `𝒜 g`.
Multiplication gives a linear map `𝒜 g ⊗[R] 𝒜 h → 𝒜 (g + h)`. Now let `G` be a group. Suppose
that `𝒜 0` is contained in the image of `R`, and that `1 = ∑ j, e j * f j` for finitely many
`e j ∈ 𝒜 g` and `f j ∈ 𝒜 (-g)`. Then the multiplication map is an isomorphism for every `h`, with
inverse `z ↦ ∑ j, e j ⊗ₜ (f j * z)`.

## Main definitions

* `TauCeti.gradedMulMap`: the multiplication map `𝒜 g ⊗[R] 𝒜 h → 𝒜 (g + h)`.
* `TauCeti.gradedMulInv`: the map `z ↦ ∑ j, e j ⊗ₜ (f j * z)`.
* `TauCeti.gradedTensorEquivMul`: the multiplication map as a linear equivalence.

## Main results

* `TauCeti.mul_mem_graded_of_mem_neg_of_mem_add`:
  multiplication by an element of degree `-g` sends the degree `g + h`
  to the degree `h`.
* `TauCeti.gradedMulMap_comp_gradedMulInv`: `gradedMulInv` is a section of the multiplication map,
  without a hypothesis on `𝒜 0`.
* `TauCeti.gradedMulInv_comp_gradedMulMap`: it is also a retraction if `𝒜 0` is contained in the
  image of `R`.
-/

public section

open scoped TensorProduct

namespace TauCeti

section Add

variable {R A G : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Add G]
  (𝒜 : G → Submodule R A) [SetLike.GradedMul 𝒜]

/-- The multiplication map `𝒜 g ⊗[R] 𝒜 h → 𝒜 (g + h)` of a graded algebra. -/
noncomputable def gradedMulMap (g h : G) : 𝒜 g ⊗[R] 𝒜 h →ₗ[R] 𝒜 (g + h) :=
  Submodule.inclusion (Submodule.mul_le.2 fun _ hx _ hy ↦ SetLike.mul_mem_graded hx hy) ∘ₗ
    Submodule.mulMap' (𝒜 g) (𝒜 h)

/-- The multiplication map sends a pure tensor `x ⊗ₜ y` to the product `x * y`. -/
@[simp]
theorem coe_gradedMulMap_tmul {g h : G} (x : 𝒜 g) (y : 𝒜 h) :
    (gradedMulMap 𝒜 g h (x ⊗ₜ[R] y) : A) = x * y := by
  simp [gradedMulMap, Submodule.val_mulMap'_tmul]

end Add

section AddGroup

variable {R A G : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddGroup G]
  (𝒜 : G → Submodule R A) [SetLike.GradedMul 𝒜]

/-- Left multiplication by an element of degree `-g` sends the degree `g + h` to the degree `h`. -/
theorem mul_mem_graded_of_mem_neg_of_mem_add {g h : G} (x : 𝒜 (-g)) {z : A} (hz : z ∈ 𝒜 (g + h)) :
    (x : A) * z ∈ 𝒜 h := by
  simpa only [neg_add_cancel_left] using SetLike.mul_mem_graded x.property hz

variable {κ : Type*} [Fintype κ] {g : G} (e : κ → 𝒜 g) (f : κ → 𝒜 (-g))

/-- The map `z ↦ ∑ j, e j ⊗ₜ (f j * z)` from `𝒜 (g + h)` to `𝒜 g ⊗[R] 𝒜 h`, for elements `e j` of
degree `g` and `f j` of degree `-g`. -/
noncomputable def gradedMulInv (h : G) : 𝒜 (g + h) →ₗ[R] 𝒜 g ⊗[R] 𝒜 h :=
  ∑ j, TensorProduct.mk R (𝒜 g) (𝒜 h) (e j) ∘ₗ
    (LinearMap.mulLeft R (f j : A)).restrict fun _ hz ↦ by
      simpa only [LinearMap.mulLeft_apply] using mul_mem_graded_of_mem_neg_of_mem_add 𝒜 (f j) hz

/-- The value of `TauCeti.gradedMulInv`. -/
@[simp]
theorem gradedMulInv_apply {h : G} (z : 𝒜 (g + h)) :
    gradedMulInv 𝒜 e f h z =
      ∑ j, e j ⊗ₜ[R]
        (⟨f j * z, mul_mem_graded_of_mem_neg_of_mem_add 𝒜 (f j) z.property⟩ : 𝒜 h) := by
  simp only [gradedMulInv, LinearMap.sum_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
    LinearMap.restrict_apply, LinearMap.mulLeft_apply]

variable {e f}

/-- If `∑ j, e j * f j = 1`, then `gradedMulInv` is a section of the multiplication map. -/
theorem gradedMulMap_comp_gradedMulInv (hef : ∑ j, (e j : A) * f j = 1) (h : G) :
    gradedMulMap 𝒜 g h ∘ₗ gradedMulInv 𝒜 e f h = .id := by
  refine LinearMap.ext fun z ↦ Subtype.ext ?_
  simp only [LinearMap.comp_apply, gradedMulInv_apply, map_sum, AddSubmonoidClass.coe_finsetSum,
    coe_gradedMulMap_tmul, LinearMap.id_apply, ← mul_assoc, ← Finset.sum_mul, hef, one_mul]

/-- If `∑ j, e j * f j = 1` and `𝒜 0` is contained in the image of `R`, then `gradedMulInv` is a
retraction of the multiplication map. -/
theorem gradedMulInv_comp_gradedMulMap (h₀ : 𝒜 0 ≤ 1) (hef : ∑ j, (e j : A) * f j = 1) (h : G) :
    gradedMulInv 𝒜 e f h ∘ₗ gradedMulMap 𝒜 g h = .id := by
  refine TensorProduct.ext' fun x y ↦ ?_
  -- The products `f j * x` have degree zero, so they are scalars `r j`.
  have hfx (j : κ) : (f j : A) * x ∈ 𝒜 0 :=
    mul_mem_graded_of_mem_neg_of_mem_add 𝒜 (f j) ((add_zero g).symm ▸ x.property)
  choose r hr using fun j ↦ Submodule.mem_one.1 (h₀ (hfx j))
  have hx : ∑ j, r j • e j = x := Subtype.ext <| by
    -- The scalars `r j` are central, which moves `f j * x` to the right of `e j`.
    simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, Algebra.smul_def,
      Algebra.commutes]
    simp only [hr, ← mul_assoc, ← Finset.sum_mul, hef, one_mul]
  rw [LinearMap.comp_apply, gradedMulInv_apply, LinearMap.id_apply]
  conv_rhs => rw [← hx, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TensorProduct.smul_tmul]
  exact congrArg _ <| Subtype.ext <| by simp [Algebra.smul_def, hr, mul_assoc]

/-- If `∑ j, e j * f j = 1` for elements `e j` of degree `g` and `f j` of degree `-g`, and `𝒜 0` is
contained in the image of `R`, then multiplication is an isomorphism from `𝒜 g ⊗[R] 𝒜 h` to
`𝒜 (g + h)`. -/
noncomputable def gradedTensorEquivMul (h₀ : 𝒜 0 ≤ 1) (hef : ∑ j, (e j : A) * f j = 1) (h : G) :
    𝒜 g ⊗[R] 𝒜 h ≃ₗ[R] 𝒜 (g + h) :=
  .ofLinearMap (gradedMulMap 𝒜 g h) (gradedMulInv 𝒜 e f h) (gradedMulMap_comp_gradedMulInv 𝒜 hef h)
    (gradedMulInv_comp_gradedMulMap 𝒜 h₀ hef h)

/-- The value of `TauCeti.gradedTensorEquivMul`. -/
@[simp]
theorem gradedTensorEquivMul_apply (h₀ : 𝒜 0 ≤ 1) (hef : ∑ j, (e j : A) * f j = 1) {h : G}
    (t : 𝒜 g ⊗[R] 𝒜 h) : gradedTensorEquivMul 𝒜 h₀ hef h t = gradedMulMap 𝒜 g h t :=
  (rfl)

/-- The inverse of `TauCeti.gradedTensorEquivMul` is `z ↦ ∑ j, e j ⊗ₜ (f j * z)`. -/
@[simp]
theorem gradedTensorEquivMul_symm_apply (h₀ : 𝒜 0 ≤ 1) (hef : ∑ j, (e j : A) * f j = 1) {h : G}
    (z : 𝒜 (g + h)) : (gradedTensorEquivMul 𝒜 h₀ hef h).symm z = gradedMulInv 𝒜 e f h z :=
  (rfl)

end AddGroup

end TauCeti
