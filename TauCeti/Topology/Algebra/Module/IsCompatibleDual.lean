/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.IsCompatibleDual

/-!
# Compatible dual systems in terms of linear functionals

Mathlib's class `LinearMap.IsCompatibleDual B` says that a topology on `E` is compatible with a
pairing `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜`, as an equality of the ranges of `B.flip` and of
`topDualPairing 𝕜 E`. This file restates it as a condition on each linear functional on `E`:
continuity is equivalent to being of the form `x ↦ B x y`
(`LinearMap.isCompatibleDual_iff_forall_continuous_iff`).

## References

* H. H. Schaefer, M. P. Wolff, *Topological Vector Spaces*, Ch. IV, §3.
-/

public section

namespace LinearMap

variable {𝕜 E F : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [t : TopologicalSpace E]
  [AddCommMonoid F] [Module 𝕜 F]

/-- A topology on `E` is compatible with the pairing `B` if and only if the continuous linear
functionals on `E` are exactly the functionals `x ↦ B x y`. -/
theorem isCompatibleDual_iff_forall_continuous_iff {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} :
    B.IsCompatibleDual ↔ ∀ f : E →ₗ[𝕜] 𝕜, Continuous f ↔ f ∈ B.flip.range := by
  have hrange (f : E →ₗ[𝕜] 𝕜) : f ∈ (topDualPairing 𝕜 E).range ↔ Continuous f :=
    ⟨fun ⟨g, hg⟩ ↦ hg ▸ g.continuous, fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩
  simp_rw [← hrange]
  exact ⟨fun h f ↦ by rw [h.range_flip], fun h ↦ ⟨Submodule.ext fun f ↦ (h f).symm⟩⟩

end LinearMap
