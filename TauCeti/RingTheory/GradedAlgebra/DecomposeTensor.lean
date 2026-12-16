/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.Algebra.GradedMonoid
public import Mathlib.LinearAlgebra.TensorProduct.Decomposition
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.DirectSum.Component

/-!
# Graded pieces of an algebra tensored on the right with an algebra

For a family of submodules `𝒜 i` of an `R`-module `A` and an `R`-module `H`, Mathlib's
`DirectSum.decomposeTensor 𝒜 H i` is the image of `𝒜 i ⊗[R] H` in `A ⊗[R] H`; it is a
decomposition of `A ⊗[R] H` when `𝒜` is one of `A`. When `A` and `H` are `R`-algebras and `𝒜`
is a graded monoid, these pieces multiply according to the grading of `A`: `A ⊗[R] H` is graded
with `H` in degree zero.

This is the right-handed companion of Mathlib's `GradedAlgebra.baseChange`, which grades
`S ⊗[R] A` by the pieces `(𝒜 i).baseChange S`. The right-handed form is the one met by
coactions `V →ₗ[R] V ⊗[R] H` of comodules: an algebra homomorphism `A →ₐ[R] A ⊗[R] H` sending
generators of degree one into the degree-one piece preserves every degree.

## Main results

* `TauCeti.DirectSum.tmul_mem_decomposeTensor`: a pure tensor with homogeneous left factor is
  homogeneous of the same degree.
* `TauCeti.DirectSum.map_homogeneousProj_comp_mapIncl` and `TauCeti.DirectSum.mapIncl_injective`:
  for decompositions of both factors, the tensor product of the homogeneous projections is a left
  inverse of the inclusion of `𝒜 i ⊗[R] ℬ k`, which is therefore injective.
* `TauCeti.DirectSum.decomposeTensor.gradedOne` and
  `TauCeti.DirectSum.decomposeTensor.gradedMul`: tensoring preserves the unit and multiplication
  grading separately, without requiring a decomposition into a direct sum; the multiplicative
  statement holds for non-unital, non-associative algebras.
* `TauCeti.DirectSum.decomposeTensor.gradedMonoid`: the pieces `decomposeTensor 𝒜 H i` form a graded
  monoid.
* `TauCeti.DirectSum.mul_mem_range_mapIncl`: when both factors are graded, the images of the
  tensor products of pieces multiply according to the bigrading.
* `TauCeti.DirectSum.mapIncl_map_lift_gMulLHom`: multiplying the pieces of both factors with
  `DirectSum.gMulLHom` agrees with the multiplication of `A ⊗[R] H`.
-/

public section

open scoped TensorProduct

open DirectSum

namespace TauCeti.DirectSum

variable {ι R A H : Type*} [CommSemiring R]

section Module

variable [AddCommMonoid A] [Module R A] [AddCommMonoid H] [Module R H] {𝒜 : ι → Submodule R A}

/-- A pure tensor whose left factor lies in `𝒜 i` lies in the `i`-th piece of `A ⊗[R] H`. -/
theorem tmul_mem_decomposeTensor {i : ι} {a : A} (ha : a ∈ 𝒜 i) (h : H) :
    a ⊗ₜ[R] h ∈ decomposeTensor 𝒜 H i := by
  rw [decomposeTensor_apply]
  exact ⟨⟨a, ha⟩ ⊗ₜ[R] h, LinearMap.rTensor_tmul _ _ _ _⟩

variable {κ : Type*} [DecidableEq ι] [DecidableEq κ] (𝒜) [Decomposition 𝒜]
  (ℬ : κ → Submodule R H) [Decomposition ℬ]

/-- For decompositions of both factors, tensoring the homogeneous projections onto `𝒜 i` and
`ℬ k` gives a left inverse of the inclusion `𝒜 i ⊗[R] ℬ k → A ⊗[R] H`. -/
@[simp]
theorem map_homogeneousProj_comp_mapIncl (i : ι) (k : κ) :
    TensorProduct.map (homogeneousProj 𝒜 i) (homogeneousProj ℬ k) ∘ₗ
      TensorProduct.mapIncl (𝒜 i) (ℬ k) = LinearMap.id := by
  rw [TensorProduct.mapIncl, ← TensorProduct.map_comp, homogeneousProj_comp_subtype,
    homogeneousProj_comp_subtype, TensorProduct.map_id]

/-- For decompositions of both factors, the inclusion `𝒜 i ⊗[R] ℬ k → A ⊗[R] H` is injective. -/
theorem mapIncl_injective (i : ι) (k : κ) :
    Function.Injective (TensorProduct.mapIncl (𝒜 i) (ℬ k)) :=
  Function.LeftInverse.injective (g := TensorProduct.map (homogeneousProj 𝒜 i)
    (homogeneousProj ℬ k)) (LinearMap.congr_fun (map_homogeneousProj_comp_mapIncl 𝒜 ℬ i k))

end Module

section One

variable [AddCommMonoidWithOne A] [Module R A] [AddCommMonoidWithOne H] [Module R H]
  (𝒜 : ι → Submodule R A)

/-- If `1 : A` has degree zero, so does `1 : A ⊗[R] H`. -/
instance decomposeTensor.gradedOne [Zero ι] [SetLike.GradedOne 𝒜] :
    SetLike.GradedOne (decomposeTensor 𝒜 H) where
  one_mem := tmul_mem_decomposeTensor (SetLike.one_mem_graded 𝒜) 1

end One

section Mul

variable [NonUnitalNonAssocSemiring A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
  [NonUnitalNonAssocSemiring H] [Module R H] [SMulCommClass R H H] [IsScalarTower R H H]
  (𝒜 : ι → Submodule R A)

/-- Tensoring on the right preserves graded multiplication; the index type only needs addition
and the algebras need be neither unital nor associative. -/
instance decomposeTensor.gradedMul [Add ι] [SetLike.GradedMul 𝒜] :
    SetLike.GradedMul (decomposeTensor 𝒜 H) where
  mul_mem i j x y hx hy := by
    rw [decomposeTensor_apply] at hx hy
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    induction x using TensorProduct.inductionOn with
    | tmul a h =>
      induction y using TensorProduct.inductionOn with
      | tmul b k =>
        simp only [LinearMap.rTensor_tmul, Submodule.subtype_apply,
          Algebra.TensorProduct.tmul_mul_tmul]
        exact tmul_mem_decomposeTensor (SetLike.mul_mem_graded a.property b.property) _
      | add y₁ y₂ h₁ h₂ =>
        simpa only [map_add, mul_add] using add_mem h₁ h₂
    | add x₁ x₂ h₁ h₂ =>
      simpa only [map_add, add_mul] using add_mem h₁ h₂

/-- Bidegrees add under multiplication: if `x` lies in the image of `𝒜 i ⊗[R] ℬ k` and `y` in
the image of `𝒜 j ⊗[R] ℬ l`, then `x * y` lies in the image of `𝒜 (i + j) ⊗[R] ℬ (k + l)`. -/
theorem mul_mem_range_mapIncl {κ : Type*} [Add ι] [Add κ] [SetLike.GradedMul 𝒜]
    {ℬ : κ → Submodule R H} [SetLike.GradedMul ℬ] {i j : ι} {k l : κ} {x y : A ⊗[R] H}
    (hx : x ∈ LinearMap.range (TensorProduct.mapIncl (𝒜 i) (ℬ k)))
    (hy : y ∈ LinearMap.range (TensorProduct.mapIncl (𝒜 j) (ℬ l))) :
    x * y ∈ LinearMap.range (TensorProduct.mapIncl (𝒜 (i + j)) (ℬ (k + l))) := by
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  induction x using TensorProduct.inductionOn with
  | tmul a h =>
    induction y using TensorProduct.inductionOn with
    | tmul b g =>
      refine ⟨⟨_, SetLike.mul_mem_graded a.property b.property⟩ ⊗ₜ
        ⟨_, SetLike.mul_mem_graded h.property g.property⟩, ?_⟩
      simp only [TensorProduct.mapIncl, TensorProduct.map_tmul, Submodule.subtype_apply,
        Algebra.TensorProduct.tmul_mul_tmul]
    | add y₁ y₂ h₁ h₂ =>
      simpa only [map_add, mul_add] using add_mem h₁ h₂
  | add x₁ x₂ h₁ h₂ =>
    simpa only [map_add, add_mul] using add_mem h₁ h₂

end Mul

variable [Semiring A] [Algebra R A] [Semiring H] [Algebra R H] (𝒜 : ι → Submodule R A)

/-- The pieces of `A ⊗[R] H` induced by a graded monoid `𝒜` on `A` form a graded monoid, with
the right tensor factor `H` in degree zero. -/
instance decomposeTensor.gradedMonoid [AddMonoid ι] [SetLike.GradedMonoid 𝒜] :
    SetLike.GradedMonoid (decomposeTensor 𝒜 H) where
  toGradedOne := inferInstance
  toGradedMul := inferInstance

/-- Multiplying the pieces of both tensor factors at once, with `DirectSum.gMulLHom` on each side,
agrees with the multiplication of `A ⊗[R] H`: for `x` in `𝒜 i ⊗[R] ℬ k` and `y` in
`𝒜 j ⊗[R] ℬ l`, the image of `x ⊗ y` in `𝒜 (i + j) ⊗[R] ℬ (k + l)` includes to `x * y`. -/
theorem mapIncl_map_lift_gMulLHom [AddMonoid ι] [SetLike.GradedMonoid 𝒜] {κ : Type*}
    [AddMonoid κ] (ℬ : κ → Submodule R H) [SetLike.GradedMonoid ℬ] {i j : ι} {k l : κ}
    (x : 𝒜 i ⊗[R] ℬ k) (y : 𝒜 j ⊗[R] ℬ l) :
    TensorProduct.mapIncl _ _ (TensorProduct.map
        (TensorProduct.lift (DirectSum.gMulLHom R fun i ↦ 𝒜 i))
        (TensorProduct.lift (DirectSum.gMulLHom R fun k ↦ ℬ k))
        (TensorProduct.tensorTensorTensorComm R _ _ _ _ (x ⊗ₜ y))) =
      TensorProduct.mapIncl _ _ x * TensorProduct.mapIncl _ _ y := by
  induction x using TensorProduct.inductionOn with
  | tmul x₁ x₂ =>
    induction y using TensorProduct.inductionOn with
    | tmul y₁ y₂ =>
      simp [TensorProduct.mapIncl, Algebra.TensorProduct.tmul_mul_tmul, DirectSum.gMulLHom,
        SetLike.coe_gMul]
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, mul_add, hy, hy']
  | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, add_mul, hx, hx']

end TauCeti.DirectSum
