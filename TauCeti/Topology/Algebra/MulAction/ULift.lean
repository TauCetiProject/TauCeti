/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MulAction

/-!
# Continuous actions on universe lifts

`M` acts on `ULift X` through `ULift.down` (`ULift.smul_down`), and `ULift X` carries the
topology induced by `ULift.down`. So the action of `M` on `ULift X` is jointly continuous
whenever the action on `X` is. Mathlib already lifts the acting monoid
(`ContinuousSMul (ULift M) X`); this file lifts the space acted on.
-/

public section

universe u v w

namespace ULift

variable {M : Type u} {X : Type v} [TopologicalSpace M] [TopologicalSpace X]

/-- `M` acts jointly continuously on `ULift X` whenever it acts jointly continuously on `X`. -/
@[to_additive /-- `M` acts jointly continuously by addition on `ULift X` whenever it acts jointly
continuously by addition on `X`. -/]
instance continuousSMul [SMul M X] [ContinuousSMul M X] : ContinuousSMul M (ULift.{w} X) :=
  -- `ULift.down` is an inducing map that carries the action on `ULift X` to the action on `X`.
  ⟨Topology.IsEmbedding.uliftDown.isInducing.continuous_iff.2 <| by
    simp only [Function.comp_def, ULift.smul_down]
    fun_prop⟩

end ULift
