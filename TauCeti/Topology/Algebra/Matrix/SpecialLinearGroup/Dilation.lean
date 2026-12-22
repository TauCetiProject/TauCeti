/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# Continuity of dilations in `SL(2, ℝ)`

The special linear group inherits the topology on matrices, whose entries in the dilation family
vary continuously with the signed real parameter.
-/

public section

namespace Matrix.SpecialLinearGroup

/-- The dilation matrix depends continuously on its signed real parameter. -/
@[fun_prop]
theorem continuous_dilation : Continuous dilation := by
  have hmatrix : Continuous fun s : ℝ ↦ (dilation s : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp only [coe_dilation]
    fun_prop
  exact (Topology.IsEmbedding.subtypeVal.continuous_iff (f := dilation)).mpr hmatrix

end Matrix.SpecialLinearGroup
