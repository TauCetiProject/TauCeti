/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Bounded continuous functions that tend to zero along a filter

For a filter `l` on a topological space `α` and a nonunital seminormed ring `R`, the bounded
continuous functions `α →ᵇ R` tending to `0` along `l` form a closed two-sided ideal.

## Main declarations

* `BoundedContinuousFunction.tendstoZeroIdeal`: the two-sided ideal of functions tending to `0`
  along `l`, which is closed (`BoundedContinuousFunction.isClosed_tendstoZeroIdeal`).
-/

public section

open Filter Topology

namespace BoundedContinuousFunction

variable {α : Type*} [TopologicalSpace α]

/-- The two-sided ideal of bounded continuous functions tending to `0` along `l`. -/
noncomputable def tendstoZeroIdeal (R : Type*) [NonUnitalSeminormedRing R] (l : Filter α) :
    TwoSidedIdeal (α →ᵇ R) :=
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

variable {R : Type*} [NonUnitalSeminormedRing R] {l : Filter α}

@[simp]
theorem mem_tendstoZeroIdeal {f : α →ᵇ R} : f ∈ tendstoZeroIdeal R l ↔ Tendsto f l (𝓝 0) :=
  TwoSidedIdeal.mem_mk' ..

instance isClosed_tendstoZeroIdeal : IsClosed (tendstoZeroIdeal R l : Set (α →ᵇ R)) := by
  have h : Equicontinuous fun (t : α) (f : α →ᵇ R) ↦ f t :=
    (LipschitzWith.uniformEquicontinuous _ 1 fun t ↦ lipschitz_eval_const t).equicontinuous
  have hc := h.isClosed_setOfPred_tendsto (l := l) (f := fun _ ↦ 0) continuous_const
  have e : (tendstoZeroIdeal R l : Set (α →ᵇ R)) = {f : α →ᵇ R | Tendsto (f ·) l (𝓝 0)} :=
    Set.ext fun _ ↦ mem_tendstoZeroIdeal
  rwa [e]

end BoundedContinuousFunction
