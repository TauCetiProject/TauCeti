/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup.Dilation

/-!
# Continuity of projective dilations

The continuous projection from `SL(2, ℝ)` to `PSL(2, ℝ)` transports continuity of the dilation
family to the quotient. This gives `Matrix.ProjectiveSpecialLinearGroup.continuous_dilation` and its
homomorphism form `Matrix.ProjectiveSpecialLinearGroup.continuous_dilationHom`.
-/

public section

open Matrix.SpecialLinearGroup (dilation)
open scoped MatrixGroups

namespace Matrix.ProjectiveSpecialLinearGroup

/-- The class of the dilation matrix depends continuously on its signed real parameter. -/
@[fun_prop]
theorem continuous_dilation : Continuous fun s : ℝ ↦ (↑(dilation s) : PSL(2, ℝ)) :=
  QuotientGroup.continuous_mk.comp SpecialLinearGroup.continuous_dilation

/-- The projective dilation homomorphism depends continuously on the real dilation parameter. -/
@[fun_prop]
theorem continuous_dilationHom :
    Continuous fun s : ℝ ↦ dilationHom (Multiplicative.ofAdd s) := by
  simpa only [dilationHom_apply, toAdd_ofAdd] using continuous_dilation

end Matrix.ProjectiveSpecialLinearGroup
