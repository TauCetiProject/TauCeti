/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-!
# The shear of a product by a continuous linear map

A continuous linear map `L : M₂ →L[R] M₁` shears the product `M₁ × M₂` along its first factor:
`(x, y) ↦ (x + L y, y)` is a continuous linear automorphism of `M₁ × M₂`, with inverse
`(x, y) ↦ (x - L y, y)`. Shears compose by adding the maps, and the shear by `0` is the identity.
Precomposing a coproduct `T.coprod B` with the shear by `L` replaces `B` by `B + T ∘L L`.

Mathlib's `ContinuousLinearEquiv.skewProd` instead shears the second factor by the first.

## Main declarations

* `ContinuousLinearMap.shearEquiv`: the shear `(x, y) ↦ (x + L y, y)` by `L`, with
  `ContinuousLinearMap.shearEquiv_zero`, `ContinuousLinearMap.shearEquiv_trans_shearEquiv` and
  `ContinuousLinearMap.shearEquiv_symm`.
* `ContinuousLinearMap.coprod_comp_shearEquiv`: precomposing with the shear,
  `(T.coprod B) ∘ L.shearEquiv = T.coprod (B + T ∘ L)`.
-/

public section

namespace ContinuousLinearMap

variable {R M M₁ M₂ : Type*} [Ring R]
  [TopologicalSpace M₁] [AddCommGroup M₁] [Module R M₁] [IsTopologicalAddGroup M₁]
  [TopologicalSpace M₂] [AddCommGroup M₂] [Module R M₂] [ContinuousAdd M₂]

/-- The **shear** `(x, y) ↦ (x + L y, y)` of `M₁ × M₂` by a continuous linear map
`L : M₂ →L[R] M₁`, a continuous linear automorphism with inverse `(x, y) ↦ (x - L y, y)`. -/
def shearEquiv (L : M₂ →L[R] M₁) : (M₁ × M₂) ≃L[R] (M₁ × M₂) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (.id R _ + (inl R M₁ M₂).comp (L.comp (snd R M₁ M₂)))
    (.id R _ + (inl R M₁ M₂).comp ((-L).comp (snd R M₁ M₂)))
    (ContinuousLinearMap.ext fun x ↦ by simp [Prod.ext_iff])
    (ContinuousLinearMap.ext fun x ↦ by simp [Prod.ext_iff])

@[simp]
theorem shearEquiv_apply (L : M₂ →L[R] M₁) (x : M₁ × M₂) :
    L.shearEquiv x = (x.1 + L x.2, x.2) := by
  simp [shearEquiv, Prod.ext_iff]

@[simp]
theorem shearEquiv_symm_apply (L : M₂ →L[R] M₁) (x : M₁ × M₂) :
    L.shearEquiv.symm x = (x.1 - L x.2, x.2) := by
  simp [shearEquiv, Prod.ext_iff, sub_eq_add_neg]

/-- The shear by `0` is the identity. -/
@[simp]
theorem shearEquiv_zero : (0 : M₂ →L[R] M₁).shearEquiv = ContinuousLinearEquiv.refl R _ :=
  ContinuousLinearEquiv.ext (funext fun x ↦ by simp)

/-- Shears compose by adding the maps. -/
theorem shearEquiv_trans_shearEquiv (L L' : M₂ →L[R] M₁) :
    L.shearEquiv.trans L'.shearEquiv = (L + L').shearEquiv :=
  ContinuousLinearEquiv.ext (funext fun x ↦ by simp [add_assoc])

/-- The inverse of the shear by `L` is the shear by `-L`. -/
theorem shearEquiv_symm (L : M₂ →L[R] M₁) : L.shearEquiv.symm = (-L).shearEquiv :=
  ContinuousLinearEquiv.ext (funext fun x ↦ by simp [sub_eq_add_neg])

/-- Precomposing the coproduct `T.coprod B` with the shear by `L` replaces `B` by `B + T ∘L L`. -/
theorem coprod_comp_shearEquiv [TopologicalSpace M] [AddCommGroup M] [Module R M]
    [ContinuousAdd M] (T : M₁ →L[R] M) (B : M₂ →L[R] M) (L : M₂ →L[R] M₁) :
    (T.coprod B).comp L.shearEquiv.toContinuousLinearMap = T.coprod (B + T.comp L) :=
  ContinuousLinearMap.ext fun x ↦ by simp [add_assoc, add_comm (B x.2)]

end ContinuousLinearMap
