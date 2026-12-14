/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Group.Units.ContinuousInv

/-!
# Continuity of the inverse transpose of invertible matrices

Let `R` be a commutative semiring with a topology, and give `GL n R` the topology of the units of
`M_n(R)`. The inverse transpose `g ↦ (g⁻¹)ᵀ` of `GL n R` is continuous. It is a homomorphism out
of a group with continuous inversion (`Units.instContinuousInv`), so by
`MonoidHom.continuous_iff_continuous_val` it suffices that the matrix `(g⁻¹)ᵀ` depends continuously
on `g`, which holds because the matrix of `g⁻¹` does.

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
  refine (MonoidHom.continuous_iff_continuous_val inverseTranspose.toMonoidHom).2 ?_
  simp only [MulEquiv.coe_toMonoidHom, coe_inverseTranspose]
  exact Units.continuous_coe_inv.matrix_transpose

end Matrix.GeneralLinearGroup
