/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
public import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Continuous linear equivalences and submodules

Mathlib's `ContinuousLinearEquiv.ofEq p q h : p ≃L[R] q`, for equal submodules `p = q`, does not
change the underlying vector (`ContinuousLinearEquiv.coe_ofEq_apply`), the continuous counterpart
of `LinearEquiv.coe_ofEq_apply`.

This file also records `ContinuousLinearEquiv.completeSpace_map`: the image of a closed submodule
under a continuous semilinear equivalence into a complete uniform space is complete.
-/

public section

namespace ContinuousLinearEquiv

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [TopologicalSpace M] [Module R M]

/-- `ContinuousLinearEquiv.ofEq` does not change the underlying vector. -/
@[simp]
theorem coe_ofEq_apply {p q : Submodule R M} (h : p = q) (x : p) :
    (ContinuousLinearEquiv.ofEq p q h x : M) = x :=
  rfl

/-- The image of a closed submodule under a continuous semilinear equivalence into a complete
uniform space is complete. -/
theorem completeSpace_map {R R₂ M M₂ : Type*} [Semiring R] [Semiring R₂]
    {σ₁₂ : R →+* R₂} {σ₂₁ : R₂ →+* R}
    [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [AddCommMonoid M₂] [Module R₂ M₂] [UniformSpace M₂] [CompleteSpace M₂]
    (e : M ≃SL[σ₁₂] M₂) {p : Submodule R M} (hp : IsClosed (p : Set M)) :
    CompleteSpace (p.map (e : M →ₛₗ[σ₁₂] M₂)) :=
  (Submodule.map_coe (e : M →ₛₗ[σ₁₂] M₂) p ▸ e.toHomeomorph.isClosed_image.mpr hp).completeSpace_coe

end ContinuousLinearEquiv
