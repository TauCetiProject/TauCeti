/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import TauCeti.LinearAlgebra.Prod.Shear
public import Mathlib.LinearAlgebra.Determinant
import TauCeti.LinearAlgebra.Determinant.Prod

/-!
# Shears of a product of topological modules

For a continuous linear map `f : M₂ →L[R] M₁`, the **shear** `(x, y) ↦ (x + f y, y)` is a
continuous linear automorphism of `M₁ × M₂` (`ContinuousLinearMap.shearEquiv`), with inverse
`(x, y) ↦ (x - f y, y)`. Mathlib's `ContinuousLinearEquiv.skewProd` shears the second factor
along the first; this is the shear of the first factor along the second. Its underlying linear
equivalence is `LinearMap.shear` of `f` (`ContinuousLinearMap.shearEquiv_toLinearEquiv`), from
which it inherits its algebraic laws.

The shear fixes `M₁ × 0` pointwise and does not change the second component
(`ContinuousLinearMap.shearEquiv_comp_inl`, `ContinuousLinearMap.snd_comp_shearEquiv`), so it maps
the subspace `M₁ × 0` onto itself (`ContinuousLinearMap.map_shearEquiv_ker_snd`). The shear
along `0` is the identity, shears compose by adding the maps and the inverse of a shear is the
shear along `-f` (`ContinuousLinearMap.shearEquiv_zero`,
`ContinuousLinearMap.shearEquiv_trans_shearEquiv`, `ContinuousLinearMap.shearEquiv_symm`).
Composing `D₁.coprod D₂` with the shear along `f` gives `D₁.coprod (D₂ + D₁ ∘ f)`
(`ContinuousLinearMap.coprod_comp_shearEquiv`). Over a commutative ring the shear has
determinant one (`ContinuousLinearMap.det_shearEquiv`).
-/

public section

namespace ContinuousLinearMap

variable {R : Type*} [Ring R]
  {M₁ : Type*} [TopologicalSpace M₁] [AddCommGroup M₁] [Module R M₁] [IsTopologicalAddGroup M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [AddCommGroup M₂] [Module R M₂]
  (f : M₂ →L[R] M₁)

/-- The **shear** of `M₁ × M₂` along `f : M₂ →L[R] M₁`: the continuous linear automorphism
`(x, y) ↦ (x + f y, y)`, with inverse `(x, y) ↦ (x - f y, y)`
(`ContinuousLinearMap.shearEquiv_apply`, `ContinuousLinearMap.shearEquiv_symm_apply`). It is
`LinearMap.shear` of `f`, which is continuous. -/
def shearEquiv : (M₁ × M₂) ≃L[R] M₁ × M₂ where
  toLinearEquiv := (f : M₂ →ₗ[R] M₁).shear
  continuous_toFun := (show Continuous fun x : M₁ × M₂ ↦ (x.1 + f x.2, x.2) by fun_prop).congr
    fun x ↦ (LinearMap.shear_apply _ x).symm
  continuous_invFun := (show Continuous fun x : M₁ × M₂ ↦ (x.1 - f x.2, x.2) by fun_prop).congr
    fun x ↦ (LinearMap.shear_symm_apply _ x).symm

/-- The underlying linear equivalence of the shear along `f` is `LinearMap.shear` of `f`. -/
@[simp]
theorem shearEquiv_toLinearEquiv : f.shearEquiv.toLinearEquiv = (f : M₂ →ₗ[R] M₁).shear :=
  (rfl)

@[simp]
theorem shearEquiv_apply (x : M₁ × M₂) : f.shearEquiv x = (x.1 + f x.2, x.2) :=
  LinearMap.shear_apply (f : M₂ →ₗ[R] M₁) x

@[simp]
theorem shearEquiv_symm_apply (x : M₁ × M₂) : f.shearEquiv.symm x = (x.1 - f x.2, x.2) :=
  LinearMap.shear_symm_apply (f : M₂ →ₗ[R] M₁) x

/-- The shear fixes `M₁ × 0` pointwise. -/
@[simp]
theorem shearEquiv_comp_inl :
    (f.shearEquiv : M₁ × M₂ →L[R] M₁ × M₂).comp (inl R M₁ M₂) = inl R M₁ M₂ :=
  ext fun x ↦ by simp

/-- The shear does not change the second component. -/
@[simp]
theorem snd_comp_shearEquiv :
    (snd R M₁ M₂).comp (f.shearEquiv : M₁ × M₂ →L[R] M₁ × M₂) = snd R M₁ M₂ :=
  ext fun x ↦ by simp

/-- The shear maps the horizontal subspace `M₁ × 0` onto itself. -/
theorem map_shearEquiv_ker_snd :
    (LinearMap.ker (LinearMap.snd R M₁ M₂)).map
        ((f.shearEquiv : M₁ × M₂ →L[R] M₁ × M₂) : M₁ × M₂ →ₗ[R] M₁ × M₂) =
      LinearMap.ker (LinearMap.snd R M₁ M₂) := by
  ext ⟨a, b⟩
  simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.snd_apply, coe_coe,
    ContinuousLinearEquiv.coe_coe, shearEquiv_apply, Prod.mk.injEq, Prod.exists]
  exact ⟨fun ⟨_, _, hb, _, hb'⟩ ↦ hb' ▸ hb, fun hb ↦ ⟨a, 0, rfl, by simp, hb.symm⟩⟩

/-- The shear along `0` is the identity. -/
@[simp]
theorem shearEquiv_zero : (0 : M₂ →L[R] M₁).shearEquiv = ContinuousLinearEquiv.refl R _ :=
  ContinuousLinearEquiv.toLinearEquiv_injective LinearMap.shear_zero

/-- Shears compose by adding the maps. -/
theorem shearEquiv_trans_shearEquiv (g : M₂ →L[R] M₁) :
    f.shearEquiv.trans g.shearEquiv = (f + g).shearEquiv :=
  ContinuousLinearEquiv.toLinearEquiv_injective <| LinearMap.shear_trans_shear _ _

/-- The inverse of the shear along `f` is the shear along `-f`. -/
theorem shearEquiv_symm : f.shearEquiv.symm = (-f).shearEquiv :=
  ContinuousLinearEquiv.toLinearEquiv_injective <| LinearMap.shear_symm _

/-- Composing `D₁.coprod D₂` with the shear along `f` gives `D₁.coprod (D₂ + D₁ ∘ f)`. -/
theorem coprod_comp_shearEquiv {M : Type*} [TopologicalSpace M] [AddCommMonoid M] [Module R M]
    [ContinuousAdd M] (D₁ : M₁ →L[R] M) (D₂ : M₂ →L[R] M) :
    (D₁.coprod D₂).comp (f.shearEquiv : M₁ × M₂ →L[R] M₁ × M₂) = D₁.coprod (D₂ + D₁.comp f) :=
  ext fun x ↦ by simp [add_assoc, add_comm]

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {R : Type*} [CommRing R]
  {M₁ : Type*} [TopologicalSpace M₁] [AddCommGroup M₁] [Module R M₁] [IsTopologicalAddGroup M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [AddCommGroup M₂] [Module R M₂]

/-- The shear along `f` has determinant one, including when `M₁ × M₂` has no finite basis. -/
theorem det_shearEquiv (f : M₂ →L[R] M₁) :
    LinearMap.det (f.shearEquiv : (M₁ × M₂) →ₗ[R] M₁ × M₂) = 1 := by
  -- The coercion to a linear map goes through `toLinearEquiv`, which is `LinearMap.shear` of `f`.
  rw [shearEquiv_toLinearEquiv, LinearMap.det_coe_shear]

end ContinuousLinearMap
