/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Topology.Algebra.MulAction

/-!
# Continuous actions on orbits and invariant subsets

A continuous action restricts to a continuous action on each orbit, and on every invariant subset
given as a `SubMulAction`.
-/

public section

namespace MulAction

instance continuousSMul_orbit {M X : Type*} [Monoid M] [TopologicalSpace M]
    [TopologicalSpace X] [MulAction M X] [ContinuousSMul M X] (x : X) :
    ContinuousSMul M (orbit M x) :=
  Topology.IsInducing.subtypeVal.continuousSMul (M := M) continuous_id
    fun {_ _} ↦ orbit.coe_smul

end MulAction

/-- A `SubMulAction` inherits the continuity of the action. -/
instance SubMulAction.continuousSMul {M X : Type*} [Monoid M] [TopologicalSpace M]
    [TopologicalSpace X] [MulAction M X] [ContinuousSMul M X] (p : SubMulAction M X) :
    ContinuousSMul M p :=
  Topology.IsInducing.subtypeVal.continuousSMul (M := M) continuous_id fun {_ _} ↦ rfl
