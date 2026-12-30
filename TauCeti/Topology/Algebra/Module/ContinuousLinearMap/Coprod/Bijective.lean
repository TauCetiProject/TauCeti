/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import TauCeti.LinearAlgebra.LinearMap.Coprod

/-!
# Injectivity and bijectivity of coproducts of continuous linear maps

For continuous linear maps `f₁ : M₁ →L[R] M` and `f₂ : M₂ →L[R] M`, the maps
`(x, y) ↦ f₁ x + f₂ y` and `(x, y) ↦ f₁ x - f₂ y` differ by the sign change of `y`, so one is
injective, or bijective, exactly when the other is. The second one is the derivative of a
difference map `(z, w) ↦ u₁ z - u₂ w`, whose zeros are the pairs with `u₁ z = u₂ w`, while
transversality of `u₁` and `u₂` at such a pair is a condition on the first.

When the ranges of `f₁` and `f₂` span `M` and `dim M₁ + dim M₂ ≤ dim M`, the first map is injective.
For instance the derivatives at a transverse double point of an `n`-manifold in a `2n`-manifold have
independent images.

## Main results

* `ContinuousLinearMap.injective_coprod_neg_iff`, `ContinuousLinearMap.bijective_coprod_neg_iff`:
  `f₁.coprod (-f₂)` is injective, resp. bijective, exactly when `f₁.coprod f₂` is. The
  corresponding statement for surjectivity is `ContinuousLinearMap.surjective_coprod_neg_iff`.
* `ContinuousLinearMap.injective_coprod_of_range_sup_eq_top`: `f₁.coprod f₂` is injective if the
  ranges span and the dimensions of the sources add up to at most that of the target.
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

/-- If the ranges of `f₁` and `f₂` span `V` and `dim V₁ + dim V₂ ≤ dim V`, the coproduct
`(x, y) ↦ f₁ x + f₂ y` is injective. -/
theorem injective_coprod_of_range_sup_eq_top {K V₁ V₂ V : Type*} [DivisionRing K]
    [TopologicalSpace V₁] [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [TopologicalSpace V₂] [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [TopologicalSpace V] [AddCommGroup V] [Module K V] [ContinuousAdd V]
    {f₁ : V₁ →L[K] V} {f₂ : V₂ →L[K] V}
    (hdim : Module.finrank K V₁ + Module.finrank K V₂ ≤ Module.finrank K V)
    (h : f₁.range ⊔ f₂.range = ⊤) : Function.Injective (f₁.coprod f₂) := by
  rw [← coe_coe, coe_coprod]
  exact LinearMap.injective_coprod_of_range_sup_eq_top hdim h

end ContinuousLinearMap
