/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Monoid.Defs
public import TauCeti.Algebra.Star.SelfAdjoint.ConjugateAction

/-!
# Continuity of the action `a • h = a h a⋆` on self-adjoint elements

In a ring with involution whose multiplication is continuous in each variable, each element `a` acts
continuously on the self-adjoint elements by `a • h = a * h * star a`
(`selfAdjoint.conjugateAction`). The involution need not be continuous, since `a` is fixed.

## Main results

* `selfAdjoint.continuousConstSMul_conjugateAction`: `h ↦ a * h * star a` is continuous.
-/

public section

namespace selfAdjoint

attribute [local instance] conjugateAction

/-- `h ↦ a * h * star a` is continuous on the self-adjoint elements. -/
theorem continuousConstSMul_conjugateAction {A : Type*} [Ring A] [StarRing A] [TopologicalSpace A]
    [SeparatelyContinuousMul A] : ContinuousConstSMul A (selfAdjoint A) :=
  ⟨fun a ↦ continuous_induced_rng.2 <| by
    simpa only [Function.comp_def, coe_conjugateAction_smul] using
      (continuous_subtypeVal.const_mul a).mul_const (star a)⟩

end selfAdjoint
