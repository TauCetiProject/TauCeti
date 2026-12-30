/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import TauCeti.LinearAlgebra.LinearMap.Coprod

/-!
# Injectivity and bijectivity of a difference coproduct of continuous linear maps

For continuous linear maps `f₁ : M₁ →L[R] M` and `f₂ : M₂ →L[R] M`, the maps
`(x, y) ↦ f₁ x + f₂ y` and `(x, y) ↦ f₁ x - f₂ y` differ by the sign change of `y`, so one is
injective, or bijective, exactly when the other is. The second one is the derivative of a
difference map `(z, w) ↦ u₁ z - u₂ w`, whose zeros are the pairs with `u₁ z = u₂ w`, while
transversality of `u₁` and `u₂` at such a pair is a condition on the first.

## Main results

* `ContinuousLinearMap.injective_coprod_neg_iff`, `ContinuousLinearMap.bijective_coprod_neg_iff`:
  `f₁.coprod (-f₂)` is injective, resp. bijective, exactly when `f₁.coprod f₂` is. The
  corresponding statement for surjectivity is `ContinuousLinearMap.surjective_coprod_neg_iff`.
-/

public section

namespace ContinuousLinearMap

variable {R M M₁ M₂ : Type*} [Ring R]
  [TopologicalSpace M] [AddCommGroup M] [IsTopologicalAddGroup M] [Module R M]
  [TopologicalSpace M₁] [AddCommMonoid M₁] [Module R M₁]
  [TopologicalSpace M₂] [AddCommGroup M₂] [Module R M₂]

/-- The difference coproduct `(x, y) ↦ f₁ x - f₂ y` of two continuous linear maps is injective if
and only if their sum coproduct is. -/
theorem injective_coprod_neg_iff (f₁ : M₁ →L[R] M) (f₂ : M₂ →L[R] M) :
    Function.Injective (f₁.coprod (-f₂)) ↔ Function.Injective (f₁.coprod f₂) := by
  rw [← coe_coe, coe_coprod, toLinearMap_neg, ← coe_coe (f₁.coprod f₂), coe_coprod]
  exact LinearMap.injective_coprod_neg_iff _ _

/-- The difference coproduct `(x, y) ↦ f₁ x - f₂ y` of two continuous linear maps is bijective if
and only if their sum coproduct is. -/
theorem bijective_coprod_neg_iff (f₁ : M₁ →L[R] M) (f₂ : M₂ →L[R] M) :
    Function.Bijective (f₁.coprod (-f₂)) ↔ Function.Bijective (f₁.coprod f₂) := by
  rw [← coe_coe, coe_coprod, toLinearMap_neg, ← coe_coe (f₁.coprod f₂), coe_coprod]
  exact LinearMap.bijective_coprod_neg_iff _ _

end ContinuousLinearMap
