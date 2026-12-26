/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.ConjTranspose.Action
import TauCeti.Topology.Instances.Matrix

/-!
# Continuity of the action through the conjugate transpose

Let `R` be a semiring with involution and a topology for which addition is continuous and
multiplication is continuous in each variable. Each pair `(g, a)` of square matrices acts
continuously on the `m × p` matrices by `(g, a) • X = g X aᴴ`. The involution need not be
continuous, since `a` is fixed.

## Main results

* `Matrix.continuousConstSMul_mulConjTransposeAction`: `X ↦ g X aᴴ` is continuous.
-/

public section

namespace Matrix

attribute [local instance] mulConjTransposeAction

/-- `X ↦ g X aᴴ` is continuous. -/
theorem continuousConstSMul_mulConjTransposeAction {R m p : Type*} [TopologicalSpace R] [Fintype m]
    [DecidableEq m] [Fintype p] [DecidableEq p] [Semiring R] [StarRing R] [ContinuousAdd R]
    [SeparatelyContinuousMul R] :
    ContinuousConstSMul (Matrix m m R × Matrix p p R) (Matrix m p R) :=
  ⟨fun x ↦ by
    simpa only [mulConjTransposeAction_smul, id_eq] using
      (continuous_id.matrix_const_mul x.1).matrix_mul_const x.2ᴴ⟩

end Matrix
