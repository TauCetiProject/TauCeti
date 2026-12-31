/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.Topology.Algebra.Group.Units

/-!
# Continuity of the inverse transpose of invertible matrices

Let `R` be a commutative semiring with a topology, and give `GL n R` the topology of the units of
`M_n(R)`. The inverse transpose `g ↦ (g⁻¹)ᵀ` of `GL n R` is continuous. It is a homomorphism out
of a group with continuous inversion (`Units.instContinuousInv`), so by
`MonoidHom.continuous_iff_continuous_val` it suffices that the matrix `(g⁻¹)ᵀ` depends continuously
on `g`, which holds because the matrix of `g⁻¹` does.

## Main definitions and results

* `Matrix.GeneralLinearGroup.continuous_inverseTranspose`: the inverse transpose of invertible
  matrices is continuous.
* `Matrix.GeneralLinearGroup.inverseTransposeContinuousMulEquiv`: the inverse transpose as an
  automorphism of the topological group `GL n R`.
* `Matrix.GeneralLinearGroup.transposeHomeomorph`: the transpose of invertible matrices as a
  homeomorphism.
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

variable (R n)

/-- The inverse transpose `g ↦ (g⁻¹)ᵀ` as an automorphism of the topological group `GL n R`. -/
def inverseTransposeContinuousMulEquiv : GL n R ≃ₜ* GL n R where
  toMulEquiv := inverseTranspose
  continuous_toFun := continuous_inverseTranspose
  continuous_invFun := by
    simpa only [MulEquiv.invFun_eq_symm, inverseTranspose_symm] using continuous_inverseTranspose

/-- The transpose of invertible matrices as a homeomorphism of `GL n R`. The isomorphism of
topological groups from `GL n R` to its opposite group given by transpose is
`Matrix.GeneralLinearGroup.transposeContinuousMulEquiv`. -/
def transposeHomeomorph : GL n R ≃ₜ GL n R :=
  (inverseTransposeContinuousMulEquiv R n).toHomeomorph.trans (Homeomorph.inv _)

variable {R n}

@[simp]
theorem inverseTransposeContinuousMulEquiv_apply (g : GL n R) :
    inverseTransposeContinuousMulEquiv R n g = inverseTranspose g :=
  (rfl)

@[simp]
theorem inverseTransposeContinuousMulEquiv_symm :
    (inverseTransposeContinuousMulEquiv R n).symm = inverseTransposeContinuousMulEquiv R n :=
  ContinuousMulEquiv.ext fun g ↦ by simp [ContinuousMulEquiv.symm_apply_eq]

@[simp]
theorem transposeHomeomorph_apply (g : GL n R) :
    transposeHomeomorph R n g = (inverseTranspose g)⁻¹ :=
  (rfl)

/-- The matrix of `transposeHomeomorph R n g` is the transpose of that of `g`. -/
theorem coe_transposeHomeomorph_apply (g : GL n R) :
    (transposeHomeomorph R n g : Matrix n n R) = (g : Matrix n n R)ᵀ := by
  rw [transposeHomeomorph_apply, ← map_inv, coe_inverseTranspose, inv_inv]

/-- Transpose is its own inverse homeomorphism. -/
@[simp]
theorem transposeHomeomorph_symm : (transposeHomeomorph R n).symm = transposeHomeomorph R n :=
  Homeomorph.ext fun g ↦ by simp [Homeomorph.symm_apply_eq]

end Matrix.GeneralLinearGroup
