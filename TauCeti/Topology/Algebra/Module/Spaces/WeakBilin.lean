/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.WeakBilin

/-!
# Evaluation for a weak bilinear topology

`WeakBilin.eval_apply` computes Mathlib's `WeakBilin.eval` using the original bilinear pairing.
-/

public section

namespace WeakBilin

/-- Evaluating the weakly continuous functional associated to `y` at `x` gives `B x y`. -/
@[simp]
theorem eval_apply {𝕜 E F : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
    [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [AddCommMonoid F] [Module 𝕜 F]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (y : F) (x : WeakBilin B) : WeakBilin.eval B y x = B x y :=
  -- `WeakBilin.eval` equips the linear map `B.flip y` with its continuity proof.
  rfl

end WeakBilin
