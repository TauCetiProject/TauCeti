/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.LinearAlgebra.Dual.Codimension

/-!
# Continuous linear maps vanishing on the kernel of a functional

A continuous linear map `A` which vanishes on the kernel of a continuous functional `ζ` has the form
`w ↦ ζ w • y` for some vector `y`, that is, `A = ζ.smulRight y`
(`ContinuousLinearMap.exists_eq_smulRight`). This is the case of one functional of
`Module.Dual.exists_eq_sum_smulRight_of_iInf_ker_le_ker`, for continuous maps.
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
  obtain ⟨y, hy⟩ := Module.Dual.exists_eq_sum_smulRight_of_iInf_ker_le_ker (ι := Unit)
    (L := fun _ ↦ (ζ : V →ₗ[𝕜] 𝕜)) (f := (A : V →ₗ[𝕜] F))
    fun w hw ↦ h w ((Submodule.mem_iInf _).1 hw ())
  refine ⟨y (), ContinuousLinearMap.coe_injective ?_⟩
  rw [hy, Fintype.sum_unique, coe_smulRight]

end ContinuousLinearMap
