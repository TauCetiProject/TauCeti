/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-!
# Shears of a product of topological modules

For a continuous linear map `f : M₂ →L[R] M₁`, the **shear** `(x, y) ↦ (x + f y, y)` is a
continuous linear automorphism of `M₁ × M₂` (`ContinuousLinearMap.shearEquiv`), with inverse
`(x, y) ↦ (x - f y, y)`. Mathlib's `ContinuousLinearEquiv.skewProd` shears the second factor
along the first; this is the shear of the first factor along the second.

The shear fixes `M₁ × 0` pointwise and does not change the second component
(`ContinuousLinearMap.shearEquiv_comp_inl`, `ContinuousLinearMap.snd_comp_shearEquiv`). The shear
along `0` is the identity, shears compose by adding the maps and the inverse of a shear is the
shear along `-f` (`ContinuousLinearMap.shearEquiv_zero`,
`ContinuousLinearMap.shearEquiv_trans_shearEquiv`, `ContinuousLinearMap.shearEquiv_symm`).
Composing `D₁.coprod D₂` with the shear along `f` gives `D₁.coprod (D₂ + D₁ ∘ f)`
(`ContinuousLinearMap.coprod_comp_shearEquiv`).
-/

public section

namespace ContinuousLinearMap

variable {R : Type*} [Ring R]
  {M₁ : Type*} [TopologicalSpace M₁] [AddCommGroup M₁] [Module R M₁] [IsTopologicalAddGroup M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [AddCommGroup M₂] [Module R M₂] [IsTopologicalAddGroup M₂]
  (f : M₂ →L[R] M₁)

/-- The **shear** of `M₁ × M₂` along `f : M₂ →L[R] M₁`: the continuous linear automorphism
`(x, y) ↦ (x + f y, y)`, with inverse `(x, y) ↦ (x - f y, y)`
(`ContinuousLinearMap.shearEquiv_apply`, `ContinuousLinearMap.shearEquiv_symm_apply`). -/
noncomputable def shearEquiv : (M₁ × M₂) ≃L[R] M₁ × M₂ :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (.id R _ + (inl R M₁ M₂).comp (f.comp (snd R M₁ M₂)))
    (.id R _ - (inl R M₁ M₂).comp (f.comp (snd R M₁ M₂)))
    (ext fun x ↦ by simp) (ext fun x ↦ by simp)

@[simp]
theorem shearEquiv_apply (x : M₁ × M₂) : f.shearEquiv x = (x.1 + f x.2, x.2) := by
  simp [shearEquiv, Prod.ext_iff]

@[simp]
theorem shearEquiv_symm_apply (x : M₁ × M₂) : f.shearEquiv.symm x = (x.1 - f x.2, x.2) := by
  simp [shearEquiv, Prod.ext_iff]

/-- The shear fixes `M₁ × 0` pointwise. -/
theorem shearEquiv_comp_inl :
    (f.shearEquiv : M₁ × M₂ →L[R] M₁ × M₂).comp (inl R M₁ M₂) = inl R M₁ M₂ :=
  ext fun x ↦ by simp

/-- The shear does not change the second component. -/
theorem snd_comp_shearEquiv :
    (snd R M₁ M₂).comp (f.shearEquiv : M₁ × M₂ →L[R] M₁ × M₂) = snd R M₁ M₂ :=
  ext fun x ↦ by simp

/-- The shear along `0` is the identity. -/
@[simp]
theorem shearEquiv_zero : (0 : M₂ →L[R] M₁).shearEquiv = ContinuousLinearEquiv.refl R _ :=
  ContinuousLinearEquiv.ext <| funext fun x ↦ by simp

/-- Shears compose by adding the maps. -/
theorem shearEquiv_trans_shearEquiv (g : M₂ →L[R] M₁) :
    f.shearEquiv.trans g.shearEquiv = (f + g).shearEquiv :=
  ContinuousLinearEquiv.ext <| funext fun x ↦ by simp [add_assoc]

/-- The inverse of the shear along `f` is the shear along `-f`. -/
theorem shearEquiv_symm : f.shearEquiv.symm = (-f).shearEquiv :=
  ContinuousLinearEquiv.ext <| funext fun x ↦ by simp [sub_eq_add_neg]

/-- Composing `D₁.coprod D₂` with the shear along `f` gives `D₁.coprod (D₂ + D₁ ∘ f)`. -/
theorem coprod_comp_shearEquiv {M : Type*} [TopologicalSpace M] [AddCommMonoid M] [Module R M]
    [ContinuousAdd M] (D₁ : M₁ →L[R] M) (D₂ : M₂ →L[R] M) :
    (D₁.coprod D₂).comp (f.shearEquiv : M₁ × M₂ →L[R] M₁ × M₂) = D₁.coprod (D₂ + D₁.comp f) :=
  ext fun x ↦ by simp [add_assoc, add_comm]

end ContinuousLinearMap
