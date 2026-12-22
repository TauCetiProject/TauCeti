/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.StarAction
import TauCeti.Topology.Instances.Matrix

/-!
# Continuity of the action through the conjugate transpose

Let `R` be a semiring with involution and a topology for which addition is continuous and
multiplication is continuous in each variable. Each element of `GL_m(R) × GL_p(R)` acts continuously
on the `m × p` matrices by `(g, a) • X = g X aᴴ`. The involution need not be continuous, since the
group element is fixed.

## Main results

* `Matrix.GeneralLinearGroup.continuousConstSMul_mulConjTransposeAction`
-/

public section

namespace Matrix.GeneralLinearGroup

attribute [local instance] mulConjTransposeAction

/-- `X ↦ g X aᴴ` is continuous. -/
theorem continuousConstSMul_mulConjTransposeAction {R m p : Type*} [TopologicalSpace R] [Fintype m]
    [DecidableEq m] [Fintype p] [DecidableEq p] [Semiring R] [StarRing R] [ContinuousAdd R]
    [SeparatelyContinuousMul R] :
    ContinuousConstSMul (GL m R × GL p R) (Matrix m p R) :=
  ⟨fun x ↦ (continuous_id.matrix_const_mul (x.1 : Matrix m m R)).matrix_mul_const
    (x.2 : Matrix p p R)ᴴ⟩

end Matrix.GeneralLinearGroup
