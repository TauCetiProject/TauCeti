/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Analysis.SpecialFunctions.Exp.Limits

/-!
# Uniform convergence at a rate

A family of functions into a pseudometric space converges uniformly to `f` along a filter `l`
when, eventually along `l`, its members are uniformly within a distance `r i` of `f` and
`r i → 0` along `l` (`TauCeti.tendstoUniformly_of_eventually_dist_le`); into a seminormed
commutative group, the bound may be stated as `‖F i a - f a‖ ≤ r i`
(`TauCeti.tendstoUniformly_of_eventually_norm_sub_le`). This is how a uniform convergence rate,
such as the exponential rate at which Floer cylinders converge to their asymptotic orbits, yields
uniform convergence. In particular, maps on `ℝ × α` that converge at the rates `C e^{-κ s}` as
`s → +∞` and `C e^{κ s}` as `s → -∞`, `κ > 0`, converge uniformly in the second variable
(`TauCeti.tendstoUniformly_ends_of_exp`), and uniformly on any set of values of the second
variable at whose points they converge at these rates (`TauCeti.tendstoUniformlyOn_ends_of_exp`).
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

/-- **Uniform convergence at the ends at an exponential rate.** Maps `u` and `du` on `ℝ × α` that
converge to `x` and `L` at the rate `C e^{-κ s}` as `s → +∞`, and maps `v` and `dv` that converge
to `x` and `L` at the rate `C e^{κ s}` as `s → -∞`, for `κ > 0`, converge uniformly in the second
variable. Floer cylinders converge in this way in `C¹`, with `du` and `dv` the derivatives of `u`
and `v`, at the ends of a broken trajectory. -/
theorem tendstoUniformly_ends_of_exp {α E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {x : α → E} {L : α → F} {u v : ℝ × α → E} {du dv : ℝ × α → F}
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t, ‖du (s, t) - L t‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t, ‖dv (s, t) - L t‖ ≤ C * Real.exp (κ * s)) :
    TendstoUniformly (fun s t ↦ u (s, t)) x atTop ∧
      TendstoUniformly (fun s t ↦ du (s, t)) L atTop ∧
      TendstoUniformly (fun s t ↦ v (s, t)) x atBot ∧
      TendstoUniformly (fun s t ↦ dv (s, t)) L atBot :=
  have hexp := Real.tendsto_const_mul_exp_neg_mul_atTop C hκ
  have hexp' := Real.tendsto_const_mul_exp_mul_atBot C hκ
  ⟨tendstoUniformly_of_eventually_norm_sub_le hexp hux,
    tendstoUniformly_of_eventually_norm_sub_le hexp hdux,
    tendstoUniformly_of_eventually_norm_sub_le hexp' hvx,
    tendstoUniformly_of_eventually_norm_sub_le hexp' hdvx⟩

/-- **Uniform convergence on a set at the ends at an exponential rate.** Maps `u` and `du` on
`ℝ × α` that converge to `x` and `L` at the rate `C e^{-κ s}` as `s → +∞`, and maps `v` and `dv`
that converge to `x` and `L` at the rate `C e^{κ s}` as `s → -∞`, for `κ > 0`, at the points of a
set `S` of the second variable, converge uniformly on `S`. Floer strips converge in this way in
`C¹`, for the times `t` in `S = [0, 1]`, at the ends of a strip broken at a chord. -/
theorem tendstoUniformlyOn_ends_of_exp {α E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {x : α → E} {L : α → F} {u v : ℝ × α → E} {du dv : ℝ × α → F}
    {S : Set α} {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ S, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ S, ‖du (s, t) - L t‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ S, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ S, ‖dv (s, t) - L t‖ ≤ C * Real.exp (κ * s)) :
    TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop S ∧
      TendstoUniformlyOn (fun s t ↦ du (s, t)) L atTop S ∧
      TendstoUniformlyOn (fun s t ↦ v (s, t)) x atBot S ∧
      TendstoUniformlyOn (fun s t ↦ dv (s, t)) L atBot S := by
  -- Restrict the second variable to `S`, where the rates hold at every point.
  obtain ⟨h₁, h₂, h₃, h₄⟩ := tendstoUniformly_ends_of_exp (x := S.domRestrict x)
    (L := S.domRestrict L)
    (u := fun p ↦ u (p.1, p.2)) (du := fun p ↦ du (p.1, p.2)) (v := fun p ↦ v (p.1, p.2))
    (dv := fun p ↦ dv (p.1, p.2)) hκ (hux.mono fun _ h t ↦ h t t.property)
    (hdux.mono fun _ h t ↦ h t t.property) (hvx.mono fun _ h t ↦ h t t.property)
    (hdvx.mono fun _ h t ↦ h t t.property)
  exact ⟨tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.2 h₁,
    tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.2 h₂,
    tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.2 h₃,
    tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.2 h₄⟩

end TauCeti
