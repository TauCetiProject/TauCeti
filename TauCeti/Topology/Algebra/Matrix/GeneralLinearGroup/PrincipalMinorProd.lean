/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Star
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd

/-!
# Continuity of the product of principal minors on the general linear group

Over a topological field `K`, the product of principal minors
`Matrix.principalMinorProd g w` is a continuous function of `g ∈ GL ι K`
(`Matrix.continuous_principalMinorProd`): it is a finite product of quotients of
determinants of submatrices of `g`, and the denominators do not vanish on invertible matrices.
If `K` has a continuous involution and `M` is invertible, `y ↦ (yᴴ M y).principalMinorProd w` is
continuous on `GL ι K` too (`Matrix.continuous_principalMinorProd_conjTranspose_mul_mul`).
-/

public section

namespace Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [TopologicalSpace K]
  [IsTopologicalDivisionRing K]

/-- The product of principal minors `m_w` is continuous on the general linear group over a
topological field: it is a product of determinants of principal submatrices and of
`det⁻¹` factors, all continuous on invertible matrices, and the denominators do not
vanish there. -/
theorem continuous_principalMinorProd (w : ι → ℤ) :
    Continuous fun g : GeneralLinearGroup ι K ↦ (g : Matrix ι ι K).principalMinorProd w := by
  have hval : Continuous fun g : GeneralLinearGroup ι K ↦ (g : Matrix ι ι K) :=
    Units.continuous_val
  simp only [principalMinorProd_def, principalMinor_def]
  refine continuous_finsetProd _ fun t _ ↦ (hval.matrix_submatrix _ _).matrix_det.div ?_
    fun g ↦ ?_
  · split_ifs
    · exact hval.matrix_det
    · exact continuous_const
  · split_ifs
    · exact GeneralLinearGroup.det_ne_zero _
    · exact one_ne_zero

/-- For an invertible matrix `M` over a topological field with a continuous involution, the product
of principal minors `y ↦ m_w(yᴴ M y)` is continuous on the general linear group. -/
theorem continuous_principalMinorProd_conjTranspose_mul_mul [StarRing K] [ContinuousStar K]
    {M : Matrix ι ι K} (hM : IsUnit M) (w : ι → ℤ) :
    Continuous fun y : GeneralLinearGroup ι K ↦
      ((y : Matrix ι ι K)ᴴ * M * y).principalMinorProd w := by
  lift M to GeneralLinearGroup ι K using hM
  have h : Continuous fun y : GeneralLinearGroup ι K ↦ star y * M * y :=
    (continuous_star.mul continuous_const).mul continuous_id
  exact ((continuous_principalMinorProd w).comp h).congr fun y ↦ by simp [star_eq_conjTranspose]

end Matrix
