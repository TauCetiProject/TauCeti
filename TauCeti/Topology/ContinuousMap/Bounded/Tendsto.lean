/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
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

When the values lie in a nonunital seminormed ring, the functions tending to `0` along `l` form a
closed two-sided ideal (`BoundedContinuousFunction.tendstoZeroIdeal`).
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

/-- The two-sided ideal of bounded continuous functions tending to `0` along `l`. -/
noncomputable def tendstoZeroIdeal (R : Type*) [NonUnitalSeminormedRing R] (l : Filter X) :
    TwoSidedIdeal (X →ᵇ R) :=
  TwoSidedIdeal.mk' {f | Tendsto f l (𝓝 0)} tendsto_const_nhds
    (fun hf hg ↦ by simpa [Pi.add_def] using Tendsto.add hf hg)
    (fun hf ↦ by simpa [Pi.neg_def] using Tendsto.neg hf)
    (fun {f g} hg ↦ squeeze_zero_norm
      (fun t ↦ (norm_mul_le (f t) (g t)).trans
        (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm t) (norm_nonneg _)))
      (by simpa using (Tendsto.norm hg).const_mul ‖f‖))
    (fun {f g} hf ↦ squeeze_zero_norm
      (fun t ↦ (norm_mul_le (f t) (g t)).trans
        (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm t) (norm_nonneg _)))
      (by simpa using (Tendsto.norm hf).mul_const ‖g‖))

variable {R : Type*} [NonUnitalSeminormedRing R] {l : Filter X}

@[simp]
theorem mem_tendstoZeroIdeal {f : X →ᵇ R} : f ∈ tendstoZeroIdeal R l ↔ Tendsto f l (𝓝 0) :=
  TwoSidedIdeal.mem_mk' ..

instance isClosed_tendstoZeroIdeal : IsClosed (tendstoZeroIdeal R l : Set (X →ᵇ R)) := by
  have e : (tendstoZeroIdeal R l : Set (X →ᵇ R)) = {f : X →ᵇ R | Tendsto f l (𝓝 0)} :=
    Set.ext fun _ ↦ mem_tendstoZeroIdeal
  rw [e]
  exact isClosed_setOf_tendsto l 0

end BoundedContinuousFunction
