/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# The matrix of a continuous endomorphism as a continuous linear equivalence

Let `b` be a finite basis of a finite-dimensional Hausdorff topological vector space `E` over a
complete nontrivially normed field `𝕜`. Reading continuous endomorphisms of `E` as matrices in `b`
is the continuous linear equivalence
`ContinuousLinearMap.toMatrixCLE b : (E →L[𝕜] E) ≃L[𝕜] Matrix ι ι 𝕜`. Its forward map is
`ContinuousLinearMap.toMatrixCLM b` (`ContinuousLinearMap.toMatrixCLE_apply`), and its inverse
sends a matrix `M` to the continuous version of `Matrix.toLin b b M`
(`ContinuousLinearMap.coe_toMatrixCLE_symm`).

The matrix of the identity is `1` (`ContinuousLinearMap.toMatrixCLM_one`). Conversely the inverse
sends `1` to the identity (`ContinuousLinearMap.toMatrixCLE_symm_one`) and products to
compositions (`ContinuousLinearMap.toMatrixCLE_symm_mul`), and it preserves determinants
(`ContinuousLinearMap.det_toMatrixCLE_symm`).
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [Module 𝕜 E] [ContinuousSMul 𝕜 E] [T2Space E]
  [Fintype ι] [DecidableEq ι]

/-- The matrix of a continuous endomorphism in a basis `b`, as a continuous linear equivalence
`(E →L[𝕜] E) ≃L[𝕜] Matrix ι ι 𝕜`. Its forward map is `ContinuousLinearMap.toMatrixCLM b`. -/
noncomputable def toMatrixCLE (b : Module.Basis ι 𝕜 E) : (E →L[𝕜] E) ≃L[𝕜] Matrix ι ι 𝕜 :=
  have := b.finiteDimensional_of_finite
  LinearEquiv.toContinuousLinearEquiv
    ((LinearMap.toContinuousLinearMap : (E →ₗ[𝕜] E) ≃ₗ[𝕜] E →L[𝕜] E).symm.trans
      (LinearMap.toMatrix b b))

/-- `ContinuousLinearMap.toMatrixCLE b` evaluates to `ContinuousLinearMap.toMatrixCLM b`. -/
@[simp]
theorem toMatrixCLE_apply (b : Module.Basis ι 𝕜 E) (f : E →L[𝕜] E) :
    toMatrixCLE b f = toMatrixCLM b f := by
  rw [toMatrixCLM_apply]
  rfl

/-- The inverse of `ContinuousLinearMap.toMatrixCLE b` reads a matrix `M` as the linear map
`Matrix.toLin b b M`. -/
@[simp]
theorem coe_toMatrixCLE_symm (b : Module.Basis ι 𝕜 E) (M : Matrix ι ι 𝕜) :
    (((toMatrixCLE b).symm M : E →L[𝕜] E) : E →ₗ[𝕜] E) = Matrix.toLin b b M :=
  (rfl)

/-- The inverse of `ContinuousLinearMap.toMatrixCLE b` evaluates as `Matrix.toLin b b`. -/
@[simp]
theorem toMatrixCLE_symm_apply (b : Module.Basis ι 𝕜 E) (M : Matrix ι ι 𝕜) (x : E) :
    (toMatrixCLE b).symm M x = Matrix.toLin b b M x :=
  (rfl)

/-- `ContinuousLinearMap.toMatrixCLM b` undoes the inverse of
`ContinuousLinearMap.toMatrixCLE b`. -/
theorem toMatrixCLM_toMatrixCLE_symm (b : Module.Basis ι 𝕜 E) (M : Matrix ι ι 𝕜) :
    toMatrixCLM b ((toMatrixCLE b).symm M) = M := by
  rw [← toMatrixCLE_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- The inverse of `ContinuousLinearMap.toMatrixCLE b` undoes
`ContinuousLinearMap.toMatrixCLM b`. -/
theorem toMatrixCLE_symm_toMatrixCLM (b : Module.Basis ι 𝕜 E) (f : E →L[𝕜] E) :
    (toMatrixCLE b).symm (toMatrixCLM b f) = f := by
  rw [← toMatrixCLE_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- The matrix of the identity in any basis is `1`. -/
theorem toMatrixCLM_one (b : Module.Basis ι 𝕜 E) : toMatrixCLM b (1 : E →L[𝕜] E) = 1 := by
  rw [toMatrixCLM_apply, one_def, coe_id, LinearMap.toMatrix_id]

/-- The inverse of `ContinuousLinearMap.toMatrixCLE b` sends `1` to the identity. -/
@[simp]
theorem toMatrixCLE_symm_one (b : Module.Basis ι 𝕜 E) : (toMatrixCLE b).symm 1 = 1 := by
  rw [ContinuousLinearEquiv.symm_apply_eq, toMatrixCLE_apply, toMatrixCLM_one]

/-- The inverse of `ContinuousLinearMap.toMatrixCLE b` sends products of matrices to
compositions. -/
@[simp]
theorem toMatrixCLE_symm_mul (b : Module.Basis ι 𝕜 E) (M N : Matrix ι ι 𝕜) :
    (toMatrixCLE b).symm (M * N) = (toMatrixCLE b).symm M ∘L (toMatrixCLE b).symm N := by
  rw [ContinuousLinearEquiv.symm_apply_eq, toMatrixCLE_apply, toMatrixCLM_comp,
    toMatrixCLM_toMatrixCLE_symm, toMatrixCLM_toMatrixCLE_symm]

/-- The inverse of `ContinuousLinearMap.toMatrixCLE b` preserves determinants. -/
@[simp]
theorem det_toMatrixCLE_symm (b : Module.Basis ι 𝕜 E) (M : Matrix ι ι 𝕜) :
    ((toMatrixCLE b).symm M).det = M.det := by
  rw [det, coe_toMatrixCLE_symm, LinearMap.det_toLin]

end ContinuousLinearMap
