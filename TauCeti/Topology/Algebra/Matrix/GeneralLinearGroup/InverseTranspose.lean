/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose

/-!
# Continuity of the inverse transpose of invertible matrices

Let `R` be a commutative semiring with a topology, and give `GL n R` the topology of the units of
`M_n(R)`. The inverse transpose `g ↦ (g⁻¹)ᵀ` of `GL n R` is continuous. A map into units is
continuous when it and its pointwise inverse are, and the inverse of `(g⁻¹)ᵀ` is `gᵀ`; both are
transposes of the matrices of a unit or of its inverse, which depend continuously on the unit.

## Main results

* `Matrix.GeneralLinearGroup.continuous_inverseTranspose`: the inverse transpose of invertible
  matrices is continuous.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {R n : Type*} [CommSemiring R] [TopologicalSpace R] [Fintype n] [DecidableEq n]

/-- The inverse transpose `g ↦ (g⁻¹)ᵀ` of invertible matrices is continuous. -/
@[continuity, fun_prop]
theorem continuous_inverseTranspose : Continuous (inverseTranspose : GL n R ≃* GL n R) := by
  -- The inverse of `(g⁻¹)ᵀ` is `gᵀ`.
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · simp only [Function.comp_def, coe_inverseTranspose]
    exact Units.continuous_coe_inv.matrix_transpose
  · simp only [← map_inv, coe_inverseTranspose, inv_inv]
    exact Units.continuous_val.matrix_transpose

end Matrix.GeneralLinearGroup
