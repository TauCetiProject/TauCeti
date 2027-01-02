/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Coproducts with the zero map on a trivial factor

Stabilizing a continuous linear map `f : M₁ →L[R] M` by a zero map on a trivial module `M₂`, as in
`(x, y) ↦ f x + 0`, changes neither injectivity nor surjectivity: the first projection
`M₁ × M₂ → M₁` is then a bijection. So a statement about stabilized operators `f.coprod ι`, for
a parameter space `M₂`, specializes to one about `f` itself, with `M₂ = Unit` and `ι = 0`
(`ContinuousLinearMap.bijective_coprod_zero_iff`).
-/

public section

namespace ContinuousLinearMap

variable {R M M₁ M₂ : Type*} [Semiring R]
  [TopologicalSpace M] [TopologicalSpace M₁] [TopologicalSpace M₂]
  [AddCommMonoid M] [Module R M] [ContinuousAdd M]
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]

/-- The coproduct `(x, y) ↦ f x` of `f` with the zero map on a trivial module is bijective exactly
when `f` is. -/
@[simp]
theorem bijective_coprod_zero_iff [Subsingleton M₂] (f : M₁ →L[R] M) :
    Function.Bijective (f.coprod (0 : M₂ →L[R] M)) ↔ Function.Bijective f := by
  have h : ⇑(f.coprod (0 : M₂ →L[R] M)) = f ∘ Prod.fst := funext fun y ↦ by simp
  rw [h]
  exact Function.Bijective.of_comp_iff f
    ⟨fun y y' h ↦ Prod.ext h (Subsingleton.elim _ _), fun x ↦ ⟨(x, 0), rfl⟩⟩

end ContinuousLinearMap
