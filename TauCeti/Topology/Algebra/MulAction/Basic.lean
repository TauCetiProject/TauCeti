/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Topology.Algebra.MulAction

/-!
# Continuous actions on individual orbits

A continuous action restricts to a continuous action on each orbit.
-/

public section

namespace MulAction

instance continuousSMul_orbit {M X : Type*} [Monoid M] [TopologicalSpace M]
    [TopologicalSpace X] [MulAction M X] [ContinuousSMul M X] (x : X) :
    ContinuousSMul M (orbit M x) :=
  Topology.IsInducing.subtypeVal.continuousSMul (M := M) continuous_id
    fun {_ _} ↦ orbit.coe_smul

end MulAction

namespace TauCeti

/-- Each orbit map of a continuous action is continuous. -/
theorem continuous_smul_const {G X : Type*} [SMul G X] [TopologicalSpace G]
    [TopologicalSpace X] [ContinuousSMul G X] (x : X) :
    Continuous (fun g : G ↦ g • x) :=
  continuous_id.smul continuous_const

end TauCeti
