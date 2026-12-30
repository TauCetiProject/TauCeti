/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Continuous linear maps vanishing on the kernel of a functional

A continuous linear map `A` which vanishes on the kernel of a continuous functional `ζ` has the form
`w ↦ ζ w • y` for some vector `y`, that is, `A = ζ.smulRight y`
(`ContinuousLinearMap.exists_eq_smulRight`).
-/

public section

namespace ContinuousLinearMap

variable {𝕜 V F : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
  [TopologicalSpace V] [AddCommGroup V] [Module 𝕜 V]
  [TopologicalSpace F] [AddCommGroup F] [Module 𝕜 F] [ContinuousSMul 𝕜 F]

/-- A continuous linear map which vanishes on the kernel of a continuous functional `ζ` is
`ζ.smulRight y` for some vector `y`. -/
theorem exists_eq_smulRight {ζ : V →L[𝕜] 𝕜} {A : V →L[𝕜] F}
    (h : ∀ w, ζ w = 0 → A w = 0) : ∃ y, A = ζ.smulRight y := by
  by_cases hζ : ∃ u, ζ u ≠ 0
  · obtain ⟨u, hu⟩ := hζ
    refine ⟨(ζ u)⁻¹ • A u, ContinuousLinearMap.ext fun w ↦ ?_⟩
    have hw : A (w - (ζ w * (ζ u)⁻¹) • u) = 0 :=
      h _ (by rw [map_sub, map_smul, smul_eq_mul, inv_mul_cancel_right₀ hu, sub_self])
    rw [smulRight_apply, smul_smul, ← map_smul]
    exact sub_eq_zero.1 (by rw [← map_sub, hw])
  · push Not at hζ
    exact ⟨0, ContinuousLinearMap.ext fun w ↦ by rw [h w (hζ w), smulRight_zero, zero_apply]⟩

end ContinuousLinearMap
