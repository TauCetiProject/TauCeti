/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
import TauCeti.Topology.Instances.Matrix

/-!
# Continuity of Kronecker products of invertible matrices

Let `R` be a commutative semiring with a topology in which multiplication is continuous, and give
`GL n R` the topology of the units of `M_n(R)`. The Kronecker product
`GL m R × GL n R → GL (m × n) R` is continuous. A map into units is continuous when it and its
pointwise inverse are, and the inverse of `A ⊗ B` is `A⁻¹ ⊗ B⁻¹`, continuous in the matrices of
the units and of their inverses.

## Main results

* `Matrix.GeneralLinearGroup.continuous_kroneckerHom`: the Kronecker product of invertible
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

end Matrix.GeneralLinearGroup
