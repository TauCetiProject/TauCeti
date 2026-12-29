/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# The algebra homomorphism given by products of continuous endomorphisms

Continuous endomorphisms `f` of `M₁` and `g` of `M₂` act componentwise on `M₁ × M₂` by
`f.prodMap g`. This file bundles `(f, g) ↦ f.prodMap g` as a homomorphism of algebras, the
continuous counterpart of Mathlib's `LinearMap.prodMapAlgHom`. For normed spaces it is continuous,
since Mathlib's `ContinuousLinearMap.prodMapL` is the same map as a continuous linear map.

## Main definitions

* `ContinuousLinearMap.prodMapAlgHom`: `ContinuousLinearMap.prodMap` as a homomorphism of algebras.

## Main results

* `ContinuousLinearMap.continuous_prodMapAlgHom`: on normed spaces, this homomorphism is continuous.
-/

public section

namespace ContinuousLinearMap

variable (R M₁ M₂ : Type*) [CommSemiring R]
  [TopologicalSpace M₁] [AddCommGroup M₁] [Module R M₁] [IsTopologicalAddGroup M₁]
  [ContinuousConstSMul R M₁]
  [TopologicalSpace M₂] [AddCommGroup M₂] [Module R M₂] [IsTopologicalAddGroup M₂]
  [ContinuousConstSMul R M₂]

/-- `ContinuousLinearMap.prodMap` as a homomorphism of algebras. -/
def prodMapAlgHom : (M₁ →L[R] M₁) × (M₂ →L[R] M₂) →ₐ[R] (M₁ × M₂ →L[R] M₁ × M₂) where
  toFun p := p.1.prodMap p.2
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  commutes' _ := by ext <;> simp

variable {R M₁ M₂}

@[simp]
theorem prodMapAlgHom_apply (p : (M₁ →L[R] M₁) × (M₂ →L[R] M₂)) :
    prodMapAlgHom R M₁ M₂ p = p.1.prodMap p.2 := (rfl)

/-- On normed spaces, the homomorphism `(f, g) ↦ f.prodMap g` is continuous. -/
@[fun_prop]
theorem continuous_prodMapAlgHom {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] :
    Continuous (prodMapAlgHom 𝕜 E F) :=
  (prodMapL 𝕜 E E F F).continuous.congr fun p ↦ by rw [prodMapL_apply, prodMapAlgHom_apply]

end ContinuousLinearMap
