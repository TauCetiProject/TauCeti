/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Continuity of projective dilations

`Matrix.ProjectiveSpecialLinearGroup.continuous_dilationHom` gives continuity of the projective
dilation homomorphism in its signed real parameter. The matrix coefficients are continuous, and
the projection from `SL(2, ℝ)` to `PSL(2, ℝ)` is continuous.
-/

public section

open Matrix.SpecialLinearGroup (coe_dilation dilation)
open scoped MatrixGroups

namespace Matrix.ProjectiveSpecialLinearGroup

/-- The projective dilation homomorphism depends continuously on the real dilation parameter. -/
@[fun_prop]
theorem continuous_dilationHom :
    Continuous fun s : ℝ ↦ dilationHom (Multiplicative.ofAdd s) := by
  have hmatrix : Continuous fun s : ℝ ↦ (dilation s : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp only [coe_dilation]
    fun_prop
  simp only [dilationHom_apply, toAdd_ofAdd]
  exact QuotientGroup.continuous_mk.comp
    (Topology.IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr hmatrix)

end Matrix.ProjectiveSpecialLinearGroup
