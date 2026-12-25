/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.TietzeExtension

/-!
# Extending circle-valued maps from simply connected closed sets

A continuous map to the circle from a closed, simply connected and locally path-connected subset of
a normal space extends to the whole space (`Circle.exists_extension_of_simplyConnectedSpace`). It
lifts along the covering map `Circle.exp : ℝ → Circle` to a real function, which extends by Tietze's
theorem. For example, a map to the circle from the unit sphere of a real normed space of finite
dimension at least three extends to the closed unit ball.

## Main results

* `Circle.exists_extension_of_simplyConnectedSpace`: circle-valued maps extend from closed, simply
  connected and locally path-connected subsets of normal spaces.
-/

public section

/-- **Circle-valued maps extend from simply connected closed sets.** A continuous map to the circle
from a closed subset of a normal space, itself simply connected and locally path-connected, extends
to the whole space: it is `exp (i θ)` for a continuous real function `θ`, which extends by Tietze's
theorem. -/
theorem Circle.exists_extension_of_simplyConnectedSpace {K : Type*} [TopologicalSpace K]
    [NormalSpace K] {S : Set K} (hS : IsClosed S) [SimplyConnectedSpace S]
    [LocallyPathConnectedSpace S] (f : C(S, Circle)) :
    ∃ g : C(K, Circle), ∀ x : S, g x = f x := by
  obtain ⟨x₀⟩ : Nonempty S := inferInstance
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts f x₀
    (Complex.arg (f x₀)) (exp_arg _)
  obtain ⟨Θ, hΘ⟩ := θ.exists_restrict_eq hS
  refine ⟨⟨fun x ↦ exp (Θ x), exp.continuous.comp (map_continuous Θ)⟩, fun x ↦ ?_⟩
  have h : Θ (x : K) = θ x := DFunLike.congr_fun hΘ x
  exact (congrArg exp h).trans (congrFun hθ x)
