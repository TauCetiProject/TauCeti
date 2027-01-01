/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Order.Cadlag
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.GridCell

/-!
# Sums over the increments of a stopped path

Let `u k 0 ≤ ⋯ ≤ u k (N k)` be finite grids which become fine, and let `ψ` be a function of two
values of a path `f`. There are two ways to restrict the sum `∑ i, ψ (f (u i), f (u (i + 1)))` to
the times before `s`:

* stop the path at `s`, which gives `∑ i, ψ (f (min (u i) s), f (min (u (i + 1)) s))`. This is how
  the quadratic variation at time `s` is approximated;
* keep the cells whose left endpoint is before `s`. This is the mass before `s` of the point masses
  `ψ (f (u i), f (u (i + 1)))` at the points `u i`.

Suppose that `ψ` vanishes at `(f s, f s)`. Then the cells which begin at `s` or later do not
contribute to the first sum, and the two sums differ only in the cell `(u i, u (i + 1)]` which
contains `s`. Suppose moreover that `f` is right-continuous at `s`, with left value `x` at `s`, and
that `ψ` is continuous at `(x, f s)`. Then the difference of the two sums tends to `0`, even if `f`
jumps at `s`. In particular, if one of them converges, then so does the other, to the same limit.

## Main results

* `ContinuousWithinAt.tendsto_sum_min_sub_sum_filter_lt`: the difference of the two sums tends
  to `0`.
* `IsCadlag.tendsto_sum_filter_lt`: for a càdlàg path and a continuous function `ψ` of its
  increments with `ψ 0 = 0`, the sums over the cells which begin before `s` have the same limit as
  the sums over the increments of the path stopped at `s`.
-/

public section

open Filter Set
open scoped Topology

/-- **Stopping a path, or keeping the cells which begin before `s`.** Let `f` be right-continuous at
`s ∈ (r, ∞)`, with left value `x` at `s`, and let `ψ` be continuous at `(x, f s)` with
`ψ (f s, f s) = 0`. Along grids which become fine, the difference between the sum of `ψ` over the
increments of `f` stopped at `s` and the sum of `ψ` over the increments of `f` on the cells with
left endpoint before `s` tends to `0`. -/
theorem ContinuousWithinAt.tendsto_sum_min_sub_sum_filter_lt {X κ E H : Type*} [LinearOrder X]
    [TopologicalSpace X] [OrderTopology X] [TopologicalSpace E] [AddCommGroup H]
    [TopologicalSpace H] [IsTopologicalAddGroup H] {J : Set X} [J.OrdConnected] {f : X → E}
    {r s : X} (hf : ContinuousWithinAt f (J ∩ Ici s) s) {x : E}
    (hx : Tendsto (fun v : Iio s ↦ f v) atTop (𝓝 x)) {ψ : E × E → H} (hψ : ContinuousAt ψ (x, f s))
    (hψ0 : ψ (f s, f s) = 0) {l : Filter κ} {u : κ → ℕ → X} {N : κ → ℕ} (hr : r ∈ J)
    (hs : s ∈ J ∩ Ioi r) (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (huJ : ∀ k, ∀ i ≤ N k, u k i ∈ J)
    (hfine : ∀ s ∈ J, ∀ U ∈ 𝓝[J ∩ Ici s] s, ∀ᶠ k in l, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k), ψ (f (min (u k i) s), f (min (u k (i + 1)) s)) -
      ∑ i ∈ Finset.range (N k) with u k i < s, ψ (f (u k i), f (u k (i + 1)))) l (𝓝 0) := by
  obtain ⟨j, hj⟩ := TauCeti.exists_forall_eventually_mem_Ioc hr (singleton_subset_iff.2 hs) hu hfine
  replace hj := hj ⟨s, rfl⟩
  generalize j ⟨s, rfl⟩ = j at hj
  have hlim := hf.tendsto_prodMk_of_mem_Ioc hr hu huJ hfine hs hx hj
  have h₁ : Tendsto (fun k ↦ ψ (f (u k (j k)), f s)) l (𝓝 (ψ (x, f s))) :=
    hψ.tendsto.comp (((continuous_fst.tendsto _).comp hlim).prodMk_nhds tendsto_const_nhds)
  have h₂ := h₁.sub (hψ.tendsto.comp hlim)
  rw [sub_self] at h₂
  refine h₂.congr' ?_
  filter_upwards [hj] with k ⟨hjN, hjs, hsj⟩
  rw [Finset.sum_filter, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem (j k) (Finset.mem_range.2 hjN) fun i hi hij ↦ ?_]
  · simp [hjs, hjs.le, hsj]
  · have hiN := Finset.mem_range.1 hi
    rcases lt_or_gt_of_ne hij with h | h
    · -- The cells before the one containing `s` end before `s`.
      have h₁ : u k (i + 1) ≤ u k (j k) := hu k hiN hjN.le h
      have h₀ : u k i ≤ u k (i + 1) := hu k hiN.le hiN i.le_succ
      have h₂ : u k i < s := h₀.trans_lt (h₁.trans_lt hjs)
      simp [h₂, h₂.le, (h₁.trans_lt hjs).le]
    · -- The cells after the one containing `s` begin after `s`.
      have h₁ : s ≤ u k i := hsj.trans (hu k hjN hiN.le h)
      simp [h₁, h₁.not_gt, h₁.trans (hu k hiN.le hiN i.le_succ), hψ0]

/-- Let `ψ` be continuous with `ψ 0 = 0`. If the sums of `ψ` over the increments of a càdlàg path
stopped at `s` converge along grids which become fine, then the sums over the cells which begin
before `s` converge to the same limit. -/
theorem IsCadlag.tendsto_sum_filter_lt {X κ E H : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] [AddGroup E] [TopologicalSpace E] [ContinuousSub E] [AddCommGroup H]
    [TopologicalSpace H] [IsTopologicalAddGroup H] {J : Set X} [J.OrdConnected] {f : X → E}
    (hf : IsCadlag f) {ψ : E → H} (hψ : Continuous ψ) (hψ0 : ψ 0 = 0) {l : Filter κ}
    {u : κ → ℕ → X} {N : κ → ℕ} {r s : X} (hr : r ∈ J) (hs : s ∈ J ∩ Ioi r)
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (huJ : ∀ k, ∀ i ≤ N k, u k i ∈ J)
    (hfine : ∀ s ∈ J, ∀ U ∈ 𝓝[J ∩ Ici s] s, ∀ᶠ k in l, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U) {L : H}
    (hL : Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k),
      ψ (f (min (u k (i + 1)) s) - f (min (u k i) s))) l (𝓝 L)) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k) with u k i < s,
      ψ (f (u k (i + 1)) - f (u k i))) l (𝓝 L) := by
  obtain ⟨f', hf', -⟩ := hf.exists_forall_tendsto_coe_Iio_atTop
  have h := ((continuousWithinAt_Ioi_iff_Ici.1 (hf.isRightContinuous s)).mono
    inter_subset_right).tendsto_sum_min_sub_sum_filter_lt (hf' s)
    (ψ := fun p : E × E ↦ ψ (p.2 - p.1)) (by fun_prop) (by simpa using hψ0) hr hs hu huJ hfine
  simpa only [sub_sub_cancel, sub_zero] using hL.sub h
