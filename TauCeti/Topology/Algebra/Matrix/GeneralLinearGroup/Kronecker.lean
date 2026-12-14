/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Group.Units.ContinuousInv
import TauCeti.Topology.Instances.Matrix

/-!
# Continuity of Kronecker products of invertible matrices

Let `R` be a commutative semiring with a topology in which multiplication is continuous, and give
`GL n R` the topology of the units of `M_n(R)`. The Kronecker product
`GL m R × GL n R → GL (m × n) R` is continuous. It is a homomorphism out of a group with
continuous inversion (`Units.instContinuousInv`), so by `MonoidHom.continuous_iff_continuous_val`
it suffices that the matrix `A ⊗ B` depends continuously on `(A, B)`, which holds because
multiplication on `R` is continuous.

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
  refine (MonoidHom.continuous_iff_continuous_val kroneckerHom).2 ?_
  simp only [coe_kroneckerHom]
  exact (Units.continuous_val.comp continuous_fst).matrix_kronecker
    (Units.continuous_val.comp continuous_snd)

end Matrix.GeneralLinearGroup
