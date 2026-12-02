/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Uniform convergence at a rate

A family of functions into a pseudometric space converges uniformly to `f` along a filter `l`
when, eventually along `l`, its members are uniformly within a distance `r i` of `f` and
`r i → 0` along `l` (`TauCeti.tendstoUniformly_of_eventually_dist_le`); into a seminormed
commutative group, the bound may be stated as `‖F i a - f a‖ ≤ r i`
(`TauCeti.tendstoUniformly_of_eventually_norm_sub_le`). This is how a uniform convergence rate,
such as the exponential rate at which Floer cylinders converge to their asymptotic orbits, yields
uniform convergence.
-/

public section

open Filter Topology

namespace TauCeti

/-- **Uniform convergence at a rate.** If eventually along `l` every `F i` is within `r i` of `f`
at every point, and `r i → 0` along `l`, then `F` converges to `f` uniformly along `l`. -/
theorem tendstoUniformly_of_eventually_dist_le {ι α β : Type*} [PseudoMetricSpace β]
    {l : Filter ι} {F : ι → α → β} {f : α → β} {r : ι → ℝ} (hr : Tendsto r l (𝓝 0))
    (h : ∀ᶠ i in l, ∀ a, dist (f a) (F i a) ≤ r i) : TendstoUniformly F f l := by
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  filter_upwards [h, hr.eventually_lt_const hε] with i hi hri a
  exact (hi a).trans_lt hri

/-- **Uniform convergence at a rate, in a seminormed commutative group.** If eventually along `l`
every `F i` is within `r i` of `f` in norm at every point, and `r i → 0` along `l`, then `F`
converges to `f` uniformly along `l`. -/
theorem tendstoUniformly_of_eventually_norm_sub_le {ι α β : Type*} [SeminormedAddCommGroup β]
    {l : Filter ι} {F : ι → α → β} {f : α → β} {r : ι → ℝ} (hr : Tendsto r l (𝓝 0))
    (h : ∀ᶠ i in l, ∀ a, ‖F i a - f a‖ ≤ r i) : TendstoUniformly F f l :=
  tendstoUniformly_of_eventually_dist_le hr (h.mono fun _ hi a ↦ by
    rw [dist_comm, dist_eq_norm]
    exact hi a)

end TauCeti
