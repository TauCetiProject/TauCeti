/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Locally uniform convergence with small bounded corrections

If `f i → g` locally uniformly on `s`, and `e i` are bounded continuous functions with `‖e i‖ → 0`,
then the corrected maps `x ↦ f i x + e i (c i x)` still converge to `g` locally uniformly on `s`,
for arbitrary maps `c i`
(`BoundedContinuousFunction.tendstoLocallyUniformlyOn_add_comp_of_tendsto_norm`). The maps `c i` may
move points without any control, as the translations and end charts in which the solutions of a
gluing problem are read: the corrections are small in the supremum norm.
-/

public section

open Filter Topology

namespace BoundedContinuousFunction

/-- **Corrections tending to zero uniformly do not change locally uniform limits.** If `f i → g`
locally uniformly on `s` and the bounded continuous functions `e i` satisfy `‖e i‖ → 0`, then
`x ↦ f i x + e i (c i x)` converges to `g` locally uniformly on `s`, for arbitrary maps `c i`. -/
theorem tendstoLocallyUniformlyOn_add_comp_of_tendsto_norm {ι X Y E : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SeminormedAddCommGroup E] {l : Filter ι} {f : ι → X → E} {g : X → E}
    {s : Set X} (hf : TendstoLocallyUniformlyOn f g l s) {e : ι → Y →ᵇ E}
    (he : Tendsto (fun i ↦ ‖e i‖) l (𝓝 0)) (c : ι → X → Y) :
    TendstoLocallyUniformlyOn (fun i x ↦ f i x + e i (c i x)) g l s := by
  have h : TendstoUniformlyOn (fun i x ↦ e i (c i x)) 0 l s :=
    Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ (he.eventually_lt_const hε).mono fun i hi x _ ↦ by
      rw [Pi.zero_apply, dist_zero_left]
      exact ((e i).norm_coe_le_norm _).trans_lt hi
  simpa using hf.fun_add h.tendstoLocallyUniformlyOn

end BoundedContinuousFunction
