/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# The projection onto the kernel of a linear form along a vector

For a continuous linear form `ℓ` on a topological vector space `M` and a vector `v` with
`ℓ v ≠ 0`, the space splits as `ker ℓ ⊕ 𝕜 v`. The projection onto `ker ℓ` along `v` sends `x` to
`x - (ℓ x / ℓ v) • v`. It is Mathlib's `ContinuousLinearMap.projKerOfRightInverse` for the right
inverse `c ↦ c • (ℓ v)⁻¹ • v` of `ℓ`.

## Main definitions

* `ContinuousLinearMap.projKerAlong`: the projection onto `ker ℓ` along `v`.

## Main results

* `ContinuousLinearMap.rightInverse_toSpanSingleton_inv_smul`: `c ↦ c • (ℓ v)⁻¹ • v` is a right
  inverse of `ℓ`.
* `ContinuousLinearMap.coe_projKerAlong_apply`: the projection sends `x` to
  `x - (ℓ x / ℓ v) • v`.
* `ContinuousLinearMap.projKerAlong_apply_self` and `ContinuousLinearMap.projKerAlong_apply_idem`:
  it kills `v` and is the identity on `ker ℓ`.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 M : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [TopologicalSpace M] [AddCommGroup M]
  [Module 𝕜 M] [ContinuousSMul 𝕜 M]

/-- For `ℓ v ≠ 0`, the map `c ↦ c • (ℓ v)⁻¹ • v` is a right inverse of the linear form `ℓ`. -/
theorem rightInverse_toSpanSingleton_inv_smul (ℓ : M →L[𝕜] 𝕜) {v : M} (hℓ : ℓ v ≠ 0) :
    Function.RightInverse (toSpanSingleton 𝕜 ((ℓ v)⁻¹ • v)) ℓ := fun c ↦ by
  simp [hℓ]

variable [IsTopologicalAddGroup M]

/-- The projection of `M` onto the kernel of a continuous linear form `ℓ` along a vector `v` with
`ℓ v ≠ 0`. -/
def projKerAlong (ℓ : M →L[𝕜] 𝕜) (v : M) (hℓ : ℓ v ≠ 0) :
    M →L[𝕜] LinearMap.ker (ℓ : M →ₗ[𝕜] 𝕜) :=
  ℓ.projKerOfRightInverse _ (ℓ.rightInverse_toSpanSingleton_inv_smul hℓ)

@[simp]
theorem coe_projKerAlong_apply (ℓ : M →L[𝕜] 𝕜) (v : M) (hℓ : ℓ v ≠ 0) (x : M) :
    (ℓ.projKerAlong v hℓ x : M) = x - (ℓ x / ℓ v) • v := by
  simp [projKerAlong, smul_smul, div_eq_mul_inv]

/-- The projection onto `ker ℓ` along `v` kills `v`. -/
@[simp]
theorem projKerAlong_apply_self (ℓ : M →L[𝕜] 𝕜) (v : M) (hℓ : ℓ v ≠ 0) :
    ℓ.projKerAlong v hℓ v = 0 := by
  ext1
  simp [hℓ]

/-- The projection onto `ker ℓ` along `v` is the identity on `ker ℓ`. -/
@[simp]
theorem projKerAlong_apply_idem (ℓ : M →L[𝕜] 𝕜) (v : M) (hℓ : ℓ v ≠ 0)
    (y : LinearMap.ker (ℓ : M →ₗ[𝕜] 𝕜)) : ℓ.projKerAlong v hℓ y = y :=
  ℓ.projKerOfRightInverse_apply_idem _ _ y

end ContinuousLinearMap
