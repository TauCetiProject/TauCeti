/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.StarAction

/-!
# Continuity of the actions through the conjugate transpose

Over a topological semiring with involution, each element of `GL_m(R) × GL_p(R)` acts continuously
on the `m × p` matrices by `(g, a) • X = g X aᴴ`. Over a topological ring, each element of `GL_p(R)`
acts continuously on the hermitian `p × p` matrices by `a • h = a h aᴴ`. The involution need not be
continuous, since the group element is fixed.

## Main results

* `Matrix.GeneralLinearGroup.continuousConstSMul_mulConjTransposeAction`
* `Matrix.GeneralLinearGroup.continuousConstSMul_selfAdjointConjAction`
-/

public section

namespace Matrix.GeneralLinearGroup

variable {R m p : Type*} [TopologicalSpace R] [Fintype m] [DecidableEq m] [Fintype p]
  [DecidableEq p]

attribute [local instance] mulConjTransposeAction selfAdjointConjAction

/-- `X ↦ g X aᴴ` is continuous. -/
theorem continuousConstSMul_mulConjTransposeAction [Semiring R] [StarRing R]
    [IsTopologicalSemiring R] :
    ContinuousConstSMul (GL m R × GL p R) (Matrix m p R) :=
  ⟨fun x ↦ by simp only [mulConjTransposeAction_smul]; fun_prop⟩

/-- `h ↦ a h aᴴ` is continuous on the hermitian matrices. -/
theorem continuousConstSMul_selfAdjointConjAction [Ring R] [StarRing R] [IsTopologicalRing R] :
    ContinuousConstSMul (GL p R) (selfAdjoint (Matrix p p R)) :=
  ⟨fun a ↦ continuous_induced_rng.2 (by
    simp only [Function.comp_def, coe_selfAdjointConjAction_smul]; fun_prop)⟩

end Matrix.GeneralLinearGroup
