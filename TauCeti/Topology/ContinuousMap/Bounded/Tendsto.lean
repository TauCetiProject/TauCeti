/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic

/-!
# Bounded continuous functions with a prescribed limit along a filter

For a filter `l` on `X` and a point `c`, the bounded continuous functions on `X` that tend to `c`
along `l` are closed under uniform limits (`BoundedContinuousFunction.isClosed_setOf_tendsto`). When
the functions take values in a real or complex normed space, they form a convex set, so they are
also closed for the weak topology
(`BoundedContinuousFunction.isClosed_toWeakSpace_image_setOf_tendsto`).
-/

public section

open Filter Topology
open scoped BoundedContinuousFunction

namespace BoundedContinuousFunction

variable {X : Type*} [TopologicalSpace X]

/-- The bounded continuous functions that tend to `c` along a filter `l` form a closed set for the
supremum distance. -/
theorem isClosed_setOf_tendsto {β : Type*} [PseudoMetricSpace β] (l : Filter X) (c : β) :
    IsClosed {f : X →ᵇ β | Tendsto f l (𝓝 c)} :=
  (LipschitzWith.uniformEquicontinuous _ 1
    lipschitz_eval_const).equicontinuous.isClosed_setOfPred_tendsto continuous_const

/-- The bounded continuous functions that tend to `c` along a filter `l` form a weakly closed
set. -/
theorem isClosed_toWeakSpace_image_setOf_tendsto (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (l : Filter X) (c : E) :
    IsClosed (toWeakSpace 𝕜 (X →ᵇ E) '' {f | Tendsto f l (𝓝 c)}) := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := .restrictScalars ℝ 𝕜 E
  refine Convex.isClosed_toWeakSpace_image 𝕜 (fun f hf g hg a b _ _ hab ↦ ?_)
    (isClosed_setOf_tendsto l c)
  have h := (hf.const_smul a).add (hg.const_smul b)
  rw [Convex.combo_self hab] at h
  exact h.congr fun x ↦ by simp

end BoundedContinuousFunction
