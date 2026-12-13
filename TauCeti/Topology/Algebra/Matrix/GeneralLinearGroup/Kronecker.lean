/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Constructions
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
import TauCeti.Topology.Instances.Matrix

/-!
# Continuity of Kronecker products and inverse transposes of invertible matrices

Let `R` be a commutative semiring with a topology, and give `GL n R` the topology of the units of
`M_n(R)`. The inverse transpose `g ↦ (g⁻¹)ᵀ` of `GL n R` is continuous, and so is the Kronecker
product `GL m R × GL n R → GL (m × n) R` when multiplication on `R` is continuous. A map into units
is continuous when it and its pointwise inverse are, and the inverse of `A ⊗ B` is `A⁻¹ ⊗ B⁻¹`
while that of `(g⁻¹)ᵀ` is `gᵀ`, all continuous in the matrices of the units and of their inverses.

## Main results

* `Matrix.GeneralLinearGroup.continuous_kroneckerHom`: the Kronecker product of invertible
  matrices is continuous.
* `Matrix.GeneralLinearGroup.continuous_inverseTranspose`: the inverse transpose of invertible
  matrices is continuous.
-/

public section

open scoped Kronecker

namespace Matrix.GeneralLinearGroup

variable {R m n : Type*} [CommSemiring R] [TopologicalSpace R] [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n]

/-- The Kronecker product `(A, B) ↦ A ⊗ B` of invertible matrices is continuous. -/
@[continuity, fun_prop]
theorem continuous_kroneckerHom [ContinuousMul R] :
    Continuous (kroneckerHom : GL m R × GL n R →* GL (m × n) R) := by
  -- The inverse of `A ⊗ B` is `A⁻¹ ⊗ B⁻¹`.
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · simp only [Function.comp_def, coe_kroneckerHom]
    exact (Units.continuous_val.comp continuous_fst).matrix_kronecker
      (Units.continuous_val.comp continuous_snd)
  · simp only [← map_inv, Prod.fst_inv, Prod.snd_inv, coe_kroneckerHom]
    exact (Units.continuous_coe_inv.comp continuous_fst).matrix_kronecker
      (Units.continuous_coe_inv.comp continuous_snd)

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
