/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Internal
public import TauCeti.LinearAlgebra.Graded.LinearMap
public import Mathlib.Algebra.GradedMonoid
public import Mathlib.Algebra.GradedMulAction
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.TensorProduct.Decomposition
public import Mathlib.RingTheory.TensorProduct.Basic

import TauCeti.Algebra.DirectSum.Internal

/-!
# Graded pieces of a module or algebra tensored on the right

For a family of submodules `𝒜 i` of an `R`-module `A` and an `R`-module `H`, Mathlib's
`DirectSum.decomposeTensor 𝒜 H i` is the image of `𝒜 i ⊗[R] H` in `A ⊗[R] H`; it is a
decomposition of `A ⊗[R] H` when `𝒜` is one of `A`. When `A` and `H` are `R`-algebras and `𝒜`
is a graded monoid, these pieces multiply according to the grading of `A`: `A ⊗[R] H` is graded
with `H` in degree zero. Likewise, a graded action on `A` gives one on `A ⊗[R] H`, through the first
factor.

This is the right-handed companion of Mathlib's `GradedAlgebra.baseChange`, which grades
`S ⊗[R] A` by the pieces `(𝒜 i).baseChange S`. The right-handed form is the one met by
coactions `V →ₗ[R] V ⊗[R] H` of comodules: an algebra homomorphism `A →ₐ[R] A ⊗[R] H` sending
generators of degree one into the degree-one piece preserves every degree.

## Main results

* `TauCeti.isHomogeneous_map_decomposeTensor`: the tensor product of a homogeneous linear map with
  a linear map of coefficient modules is homogeneous.
* `TauCeti.rTensor_map_apply_of_mem_decomposeTensor`:
  `g ⊗ ψ` commutes with `dM ⊗ id` and `dM' ⊗ id` on homogeneous elements when `g`
  commutes with `dM` and `dM'` there.
* `TauCeti.DirectSum.tmul_mem_decomposeTensor`: a pure tensor with homogeneous left factor is
  homogeneous of the same degree, and `TauCeti.DirectSum.decomposeTensor_le`: a submodule contains
  the `i`-th piece as soon as it contains these pure tensors.
* `TauCeti.DirectSum.decomposeTensor.decomposition`: Mathlib's decomposition
  `DirectSum.tensorDecomposition` of `A ⊗[R] H`, as an instance.
* `TauCeti.DirectSum.mem_decomposeTensor_iff_rTensor_eq`: the `i`-th piece consists of the elements
  fixed by a projection of `A` to `𝒜 i`, tensored with `H`.
* `TauCeti.DirectSum.decomposeTensor.gradedOne` and
  `TauCeti.DirectSum.decomposeTensor.gradedMul`: tensoring preserves the unit and multiplication
  grading separately, without requiring a decomposition into a direct sum; the multiplicative
  statement holds for non-unital, non-associative algebras.
* `TauCeti.DirectSum.decomposeTensor.gradedSMul`: an action on `A` that adds degrees does so on
  `A ⊗[R] H`.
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

/-- A submodule contains the `i`-th piece of `A ⊗[R] H` as soon as it contains the pure tensors
whose left factor lies in `𝒜 i`. -/
theorem decomposeTensor_le {i : ι} {C : Submodule R (A ⊗[R] H)}
    (h : ∀ a ∈ 𝒜 i, ∀ y : H, a ⊗ₜ[R] y ∈ C) : decomposeTensor 𝒜 H i ≤ C := by
  rw [decomposeTensor_apply]
  rintro _ ⟨z, rfl⟩
  induction z using TensorProduct.inductionOn with
  | tmul x y => exact h x x.property y
  | add z w hz hw => rw [map_add]; exact add_mem hz hw

/-- If an action on `A` adds degrees, so does the action on the first factor of `A ⊗[R] H`. -/
instance decomposeTensor.gradedSMul {κ S σ : Type*} [VAdd κ ι] [Semiring S] [Module S A]
    [SMulCommClass R S A] [SetLike σ S] {𝒮 : κ → σ} [SetLike.GradedSMul 𝒮 𝒜] :
    SetLike.GradedSMul 𝒮 (decomposeTensor 𝒜 H) where
  smul_mem {i j a z} ha hz := by
    have := SMulCommClass.symm R S (A ⊗[R] H)
    refine decomposeTensor_le (C := (decomposeTensor 𝒜 H (i +ᵥ j)).comap
      (DistribSMul.toLinearMap R (A ⊗[R] H) a)) (fun x hx y ↦ ?_) hz
    exact tmul_mem_decomposeTensor (SetLike.GradedSMul.smul_mem ha hx) y

section Projection

variable {i : ι} {p : A →ₗ[R] A}

/-- A linear map with values in `𝒜 i`, tensored with `H`, takes values in the `i`-th piece of
`A ⊗[R] H`. -/
theorem rTensor_mem_decomposeTensor (hp : ∀ a, p a ∈ 𝒜 i) (z : A ⊗[R] H) :
    p.rTensor H z ∈ decomposeTensor 𝒜 H i := by
  rw [decomposeTensor_apply, ← LinearMap.subtype_comp_codRestrict p (𝒜 i) hp,
    LinearMap.rTensor_comp_apply]
  exact LinearMap.mem_range_self ..

/-- Let `p` be a projection of `A` to `𝒜 i`, for example `GradedAlgebra.proj` for a graded algebra
or `TauCeti.homogeneousComponent` for a decomposed module. An element of `A ⊗[R] H` lies in the
`i`-th piece if and only if it is fixed by `p` tensored with `H`. -/
theorem mem_decomposeTensor_iff_rTensor_eq (hp : LinearMap.IsProj (𝒜 i) p) {z : A ⊗[R] H} :
    z ∈ decomposeTensor 𝒜 H i ↔ p.rTensor H z = z := by
  refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ rTensor_mem_decomposeTensor hp.map_mem z⟩
  rw [decomposeTensor_apply] at hz
  obtain ⟨y, rfl⟩ := hz
  rw [← LinearMap.rTensor_comp_apply]
  congr 2
  ext x
  exact hp.map_id x x.property

end Projection

end Module

end TauCeti.DirectSum

namespace TauCeti

/-- If `g` is homogeneous of degree `n`, so is `g ⊗ ψ` for the gradings by the degree of the first
factor. -/
theorem isHomogeneous_map_decomposeTensor {ι : Type*} [Add ι]
    {R M M' N N' : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid M'] [Module R M'] [AddCommMonoid N] [Module R N] [AddCommMonoid N']
    [Module R N'] {ℳ : ι → Submodule R M} {ℳ' : ι → Submodule R M'} {g : M →ₗ[R] M'} {n : ι}
    (hg : LinearMap.IsHomogeneous g ℳ ℳ' n) (ψ : N →ₗ[R] N') :
    LinearMap.IsHomogeneous (TensorProduct.map g ψ) (DirectSum.decomposeTensor ℳ N)
      (DirectSum.decomposeTensor ℳ' N') n :=
  LinearMap.isHomogeneous_def.mpr fun q _ hz ↦
    DirectSum.decomposeTensor_le
      (C := (DirectSum.decomposeTensor ℳ' N' (q + n)).comap (TensorProduct.map g ψ))
      (fun _ hx _ ↦ DirectSum.tmul_mem_decomposeTensor (hg.map_mem hx) _) hz

/-- If `g` commutes with the differentials `dM` and `dM'` on the homogeneous elements, then `g ⊗ ψ`
commutes with the differentials `dM ⊗ id` and `dM' ⊗ id` on the homogeneous elements. -/
theorem rTensor_map_apply_of_mem_decomposeTensor {ι R M M' N N' : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M'] [AddCommMonoid N] [Module R N]
    [AddCommMonoid N'] [Module R N'] {ℳ : ι → Submodule R M}
    {dM : M →ₗ[R] M} {dM' : M' →ₗ[R] M'} {g : M →ₗ[R] M'}
    (hcomm : ∀ p (x : ℳ p), dM' (g x) = g (dM x)) (ψ : N →ₗ[R] N') (p : ι)
    (z : DirectSum.decomposeTensor ℳ N p) :
    dM'.rTensor N' (TensorProduct.map g ψ z) = TensorProduct.map g ψ (dM.rTensor N z) :=
  DirectSum.decomposeTensor_le (C := LinearMap.eqLocus (dM'.rTensor N' ∘ₗ TensorProduct.map g ψ)
    (TensorProduct.map g ψ ∘ₗ dM.rTensor N))
    (fun x hx y ↦ by simp [LinearMap.mem_eqLocus, hcomm p ⟨x, hx⟩]) z.property

end TauCeti

namespace TauCeti.DirectSum

variable {ι R A H : Type*} [CommSemiring R]

section Decomposition

variable [AddCommMonoid A] [Module R A] [AddCommGroup H] [Module R H]

/-- A decomposition of `A` induces the decomposition of `A ⊗[R] H` with pieces
`decomposeTensor 𝒜 H i`. -/
noncomputable instance decomposeTensor.decomposition [DecidableEq ι] (𝒜 : ι → Submodule R A)
    [Decomposition 𝒜] : Decomposition (decomposeTensor 𝒜 H) :=
  tensorDecomposition 𝒜 H

/-- The homogeneous component of a pure tensor is obtained by projecting its first factor. -/
@[simp]
lemma decompose_decomposeTensor_tmul [DecidableEq ι] (𝒜 : ι → Submodule R A)
    [Decomposition 𝒜] (a : A) (h : H) (i : ι) :
    (decompose (decomposeTensor 𝒜 H) (a ⊗ₜ[R] h) i : A ⊗[R] H) =
      (decompose 𝒜 a i : A) ⊗ₜ[R] h := by
  exact (_root_.DirectSum.map_decompose_shift 𝒜 (decomposeTensor 𝒜 H)
    ((TensorProduct.mk R A H).flip h).toAddMonoidHom id Function.injective_id
    (fun _ _ ha ↦ tmul_mem_decomposeTensor ha h) i a).symm

end Decomposition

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
