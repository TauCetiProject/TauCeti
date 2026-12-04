/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Uniform convergence of maps periodic in the second variable

A family of functions of period `c > 0` that converges uniformly on one period `[0, c]` to a
function of period `c` converges uniformly on the whole line, or more generally on any Archimedean
linearly ordered additive group (`Function.Periodic.tendstoUniformly_of_tendstoUniformlyOn_Icc`).
For normed targets, a bound on `[0, c]` by a rate tending to zero suffices
(`Function.Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le`).

In particular, let `u : α × ℝ → V` have period `c > 0` in its second variable, and let the loops
`t ↦ u (s, t)` converge uniformly on one period `[0, c]` to a continuous loop `x` of period `c`
along a filter `l` in `s`. By periodicity the convergence is uniform on all of `ℝ`, so `u` converges
to `x t` jointly in `(s, t)` along `l ×ˢ 𝓝 t` (`TauCeti.tendsto_prod_of_tendstoUniformlyOn_Icc`).

This is how a Floer cylinder `u : ℝ × S¹ → V`, lifted to a map of period one in `t`, converging
uniformly to periodic orbits at its ends, is seen to converge to them along the ends of the plane.
-/

public section

open Filter Set Function
open scoped Topology Uniformity

namespace Function

/-- A family of functions of period `c > 0` converging uniformly on one period `[0, c]` to a
function of period `c` converges uniformly on the whole domain, which may be any Archimedean
linearly ordered additive group. -/
theorem Periodic.tendstoUniformly_of_tendstoUniformlyOn_Icc {ι α β : Type*} [UniformSpace α]
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β] [Archimedean β]
    {l : Filter ι} {f : ι → β → α} {g : β → α} {c : β} (hf : ∀ i, Periodic (f i) c)
    (hg : Periodic g c) (hc : 0 < c) (h : TendstoUniformlyOn f g l (Icc 0 c)) :
    TendstoUniformly f g l := fun U hU ↦ by
  filter_upwards [h U hU] with i hi x
  have hp : Periodic (fun t ↦ (g t, f i t)) c := fun t ↦ by simp only [hg t, hf i t]
  obtain ⟨y, hy, he⟩ := hp.exists_mem_Ico₀ hc x
  rw [he]
  exact hi y (Ico_subset_Icc_self hy)

/-- A family of functions of period `p > 0` which, eventually along `l`, are within `c i` of a
function of period `p` on one period `[0, p]`, for a rate `c` tending to zero along `l`, converges
uniformly. The domain may be any Archimedean linearly ordered additive group. -/
theorem Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le {ι β E : Type*}
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β] [Archimedean β]
    [SeminormedAddCommGroup E] {f : ι → β → E} {g : β → E} {p : β} (hp : 0 < p)
    (hf : ∀ i, Periodic (f i) p) (hg : Periodic g p) {l : Filter ι} {c : ι → ℝ}
    (hc : Tendsto c l (𝓝 0)) (h : ∀ᶠ i in l, ∀ t ∈ Icc 0 p, ‖f i t - g t‖ ≤ c i) :
    TendstoUniformly f g l := by
  refine Periodic.tendstoUniformly_of_tendstoUniformlyOn_Icc hf hg hp
    (Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_)
  filter_upwards [h, (tendsto_order.1 hc).2 ε hε] with i hi hci t ht
  rw [dist_comm, dist_eq_norm]
  exact (hi t ht).trans_lt hci

end Function

namespace TauCeti

/-- A map `u` of period `c > 0` in its second variable whose loops `t ↦ u (s, t)` converge
uniformly on `[0, c]` to a continuous loop `x` of period `c` along a filter `l` in `s` converges to
`x t` jointly in `(s, t)`. -/
theorem tendsto_prod_of_tendstoUniformlyOn_Icc {α V : Type*} [UniformSpace V] {u : α × ℝ → V}
    {c : ℝ} (hc : 0 < c) (hper : ∀ s t, u (s, t + c) = u (s, t)) {x : ℝ → V} (hx : Continuous x)
    (hxper : Periodic x c) {l : Filter α}
    (h : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 c)) (t : ℝ) :
    Tendsto u (l ×ˢ 𝓝 t) (𝓝 (x t)) := by
  -- By periodicity, the convergence is uniform in `t ∈ ℝ`, also along `l ×ˢ 𝓝 t`.
  have hU : TendstoUniformly (fun q : α × ℝ ↦ fun t ↦ u (q.1, t)) x (l ×ˢ 𝓝 t) := fun U hU ↦
    tendsto_fst.eventually
      (Periodic.tendstoUniformly_of_tendstoUniformlyOn_Icc (fun s t ↦ hper s t) hxper hc h U hU)
  exact hU.tendsto_comp hx.continuousAt tendsto_snd

end TauCeti
