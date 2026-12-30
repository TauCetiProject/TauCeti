/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Indicator
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Separation.Basic

/-!
# Continuity of indicator functions away from the frontier

The indicator of a set `s` of a function continuous on the interior of `s` is continuous at every
point off the frontier of `s` (`ContinuousOn.continuousAt_indicator`), hence continuous on every
set disjoint from the frontier. Applied to a spectrum, this is the continuity of the indicator
that the continuous functional calculus needs to define a spectral projection. At a point of the
frontier, the indicator of a function continuous there is still continuous there if the function
vanishes at that point (`ContinuousAt.indicator`). For an open set `s`, a function continuous on `s`
that tends to `0` at the frontier of `s` from inside `s` has a continuous indicator, whatever its
values outside `s` (`ContinuousOn.continuous_indicator_of_tendsto_frontier`).

The frontier of `s` may also meet `t`, as long as `s` lies in a set `u` whose frontier avoids `t`
and which meets `t` in finitely many points: then every point of `t ∩ u` is isolated in `t`, and
the indicator vanishes near every other point of `t`. For a spectrum `t`, this covers the
indicator of `[0, c]` when only finitely many spectral values lie in `[-c, c]`.

Along any filter, the indicators of varying sets `S u` at a point `p` tend to the indicator of
`S₀` at `p` as soon as `p` eventually lies in `S u` exactly when it lies in `S₀`
(`tendsto_indicator_apply_of_eventually_mem_iff`).

## Main results

* `ContinuousAt.eventually_mulIndicator_neg_eq`: the multiplicative indicator of a constant on
  `{v | f v < 0}` is locally constant near a point where `f` is continuous and nonzero.

* `ContinuousAt.mulIndicator`, `ContinuousAt.indicator`: the indicator `s.indicator f` is
  continuous at a point where `f` is continuous, provided `f` vanishes there if it lies on the
  frontier of `s`.
* `ContinuousOn.continuousOn_mulIndicator_of_disjoint_frontier`,
  `ContinuousOn.continuousOn_indicator_of_disjoint_frontier`: the indicator `s.indicator f` is
  continuous on every set disjoint from `frontier s`.
* `ContinuousOn.continuous_mulIndicator_of_tendsto_frontier`,
  `ContinuousOn.continuous_indicator_of_tendsto_frontier`: the indicator `s.indicator f` of a
  function continuous on an open set `s` is continuous if `f` tends to `0` at `frontier s` from
  inside `s`.
* `Set.Finite.continuousOn_mulIndicator`, `Set.Finite.continuousOn_indicator`: the indicator
  `s.indicator f` is continuous on `t` if `s ⊆ u`, the frontier of `u` avoids `t`, and `t ∩ u` is
  finite.
* `ContinuousOn.continuousOn_indicator_of_continuousOn_indicator_one`: if `s.indicator 1` is
  continuous on `t`, then so is `s.indicator f` for every `f` continuous within `t` on `s ∩ t`.
* `tendsto_mulIndicator_apply_of_eventually_mem_iff`,
  `tendsto_indicator_apply_of_eventually_mem_iff`: pointwise convergence of the indicators of
  varying sets.
-/

public section

open Filter Topology

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] [One β] {f : α → β}
  {s t : Set α}

/-- The multiplicative indicator `s.mulIndicator f` of a function continuous at `x` is continuous
at `x` if `f x = 1` when `x` lies on the frontier of `s`: off the frontier the indicator agrees near
`x` with `f` or with `1`, and on the frontier both `f` and `1` tend to `1`. -/
@[to_additive /-- The indicator `s.indicator f` of a function continuous at `x` is continuous at `x`
if `f x = 0` when `x` lies on the frontier of `s`: off the frontier the indicator agrees near `x`
with `f` or with `0`, and on the frontier both `f` and `0` tend to `0`. -/]
protected theorem ContinuousAt.mulIndicator {x : α} (hs : x ∈ frontier s → f x = 1)
    (hf : ContinuousAt f x) : ContinuousAt (s.mulIndicator f) x := by
  by_cases hx : x ∈ frontier s
  · classical
    have hf1 : Tendsto f (𝓝 x) (𝓝 1) := hs hx ▸ hf
    rw [ContinuousAt, Set.mulIndicator_apply_eq_one.2 fun _ ↦ hs hx,
      ← Set.piecewise_eq_mulIndicator]
    exact (tendsto_inf_left hf1).piecewise (tendsto_inf_left tendsto_const_nhds)
  rw [← Set.mem_compl_iff, compl_frontier_eq_union_interior] at hx
  obtain h | h := hx
  · exact hf.congr (Filter.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.1 h)
      fun y hy ↦ (Set.mulIndicator_of_mem hy f).symm)
  · exact continuousAt_const.congr (Filter.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.1 h)
      fun y hy ↦ (Set.mulIndicator_of_notMem hy f).symm)

/-- The multiplicative indicator `s.mulIndicator f` of a function continuous on the interior of `s`
is continuous on every set disjoint from the frontier of `s`. -/
@[to_additive /-- The indicator `s.indicator f` of a function continuous on the interior of `s` is
continuous on every set disjoint from the frontier of `s`. -/]
theorem ContinuousOn.continuousOn_mulIndicator_of_disjoint_frontier
    (hf : ContinuousOn f (interior s)) (ht : Disjoint (frontier s) t) :
    ContinuousOn (s.mulIndicator f) t := fun _ hx ↦
  (hf.continuousAt_mulIndicator (ht.notMem_of_mem_right hx)).continuousWithinAt

/-- The multiplicative indicator `s.mulIndicator f` of a function continuous on the open set `s` is
continuous if `f` tends to `1` at every frontier point of `s` from inside `s`. Nothing is assumed of
`f` outside `s`. -/
@[to_additive /-- The indicator `s.indicator f` of a function continuous on the open set `s` is
continuous if `f` tends to `0` at every frontier point of `s` from inside `s`. Nothing is assumed of
`f` outside `s`. -/]
theorem ContinuousOn.continuous_mulIndicator_of_tendsto_frontier (hf : ContinuousOn f s)
    (hs : IsOpen s) (h : ∀ x ∈ frontier s, Tendsto f (𝓝[s] x) (𝓝 1)) :
    Continuous (s.mulIndicator f) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  by_cases hx : x ∈ frontier s
  · have hxs : x ∉ s := (hs.frontier_eq ▸ hx).2
    rw [ContinuousAt, Set.mulIndicator_of_notMem hxs, ← nhdsWithin_univ, ← Set.union_compl_self s,
      nhdsWithin_union]
    exact ((h x hx).congr' <| eventually_nhdsWithin_of_forall
      fun y hy ↦ (Set.mulIndicator_of_mem hy f).symm).sup <| tendsto_const_nhds.congr' <|
        eventually_nhdsWithin_of_forall fun y hy ↦ (Set.mulIndicator_of_notMem hy f).symm
  · exact (hf.mono interior_subset).continuousAt_mulIndicator hx

/-- The multiplicative indicator `s.mulIndicator f` is continuous on `t` if `s` lies in a set `u`
whose frontier avoids `t` and which meets `t` in finitely many points. -/
@[to_additive /-- The indicator `s.indicator f` is continuous on `t` if `s` lies in a set `u` whose
frontier avoids `t` and which meets `t` in finitely many points. -/]
theorem Set.Finite.continuousOn_mulIndicator [T1Space α] {u : Set α} (hfin : (t ∩ u).Finite)
    (hsu : s ⊆ u) (ht : Disjoint (frontier u) t) : ContinuousOn (s.mulIndicator f) t := by
  intro x hx
  by_cases hxu : x ∈ closure u
  · -- `x` is in the interior of `u`, which meets `t` in finitely many points: it is isolated.
    have hxi : x ∈ interior u := by
      by_contra h
      exact ht.notMem_of_mem_right hx ⟨hxu, h⟩
    have hfin' : ((t ∩ u) \ {x}).Finite := hfin.sdiff
    have hev : ∀ᶠ y in 𝓝[t] x, y = x := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (inter_mem
        (mem_interior_iff_mem_nhds.1 hxi) (hfin'.isClosed.compl_mem_nhds (by simp)))]
        with y hyt hy
      by_contra hne
      exact hy.2 ⟨⟨hyt, hy.1⟩, hne⟩
    exact continuousWithinAt_const.congr_of_eventuallyEq
      (hev.mono fun y hy ↦ by rw [hy]) rfl
  · -- Away from the closure of `u` the indicator is `1`.
    have hev : ∀ᶠ y in 𝓝[t] x, s.mulIndicator f y = 1 := by
      filter_upwards [nhdsWithin_le_nhds (isClosed_closure.compl_mem_nhds hxu)] with y hy
      exact Set.mulIndicator_of_notMem (fun hys ↦ hy (subset_closure (hsu hys))) f
    exact continuousWithinAt_const.congr_of_eventuallyEq hev
      (Set.mulIndicator_of_notMem (fun hxs ↦ hxu (subset_closure (hsu hxs))) f)

/-- If the indicator `s.indicator 1` is continuous on `t`, then near each point of `t` the points of
`t` lie all in `s` or all outside it. So the indicator `s.indicator f` is continuous on `t` as soon
as `f` is continuous within `t` at the points of `s ∩ t`, even where `f` is not continuous outside
`s`. -/
theorem ContinuousOn.continuousOn_indicator_of_continuousOn_indicator_one {γ M : Type*} [Zero γ]
    [One γ] [NeZero (1 : γ)] [TopologicalSpace γ] [T1Space γ] [Zero M] [TopologicalSpace M]
    {f : α → M} (h₁ : ContinuousOn (s.indicator (1 : α → γ)) t)
    (hf : ∀ y ∈ s ∩ t, ContinuousWithinAt f t y) : ContinuousOn (s.indicator f) t := by
  intro y hy
  by_cases hys : y ∈ s
  · have hev : ∀ᶠ z in 𝓝[t] y, z ∈ s := by
      filter_upwards [(h₁ y hy).eventually (isOpen_compl_singleton.mem_nhds
        (show s.indicator (1 : α → γ) y ∈ ({0}ᶜ : Set γ) by simp [hys]))] with z hz
      by_contra hzs
      simp [hzs] at hz
    exact (hf y ⟨hys, hy⟩).congr_of_eventuallyEq
      (hev.mono fun z hz ↦ Set.indicator_of_mem hz f) (Set.indicator_of_mem hys f)
  · have hev : ∀ᶠ z in 𝓝[t] y, z ∉ s := by
      filter_upwards [(h₁ y hy).eventually (isOpen_compl_singleton.mem_nhds
        (show s.indicator (1 : α → γ) y ∈ ({1}ᶜ : Set γ) by simp [hys]))] with z hz hzs
      simp [hzs] at hz
    exact continuousWithinAt_const.congr_of_eventuallyEq
      (hev.mono fun z hz ↦ Set.indicator_of_notMem hz f) (Set.indicator_of_notMem hys f)

/-- The factor on the negative set of a continuous function is locally constant off its zeros. -/
theorem ContinuousAt.eventually_mulIndicator_neg_eq {V G R : Type*}
    [TopologicalSpace V] [One G] [LinearOrder R] [Zero R] [TopologicalSpace R]
    [OrderClosedTopology R]
    (c : G) {θ : V} {f : V → R} (hf : ContinuousAt f θ) (hθ : f θ ≠ 0) :
    ∀ᶠ φ in 𝓝 θ, {v | f v < 0}.mulIndicator (fun _ => c) φ =
      {v | f v < 0}.mulIndicator (fun _ => c) θ := by
  rcases hθ.lt_or_gt with hlt | hgt
  · filter_upwards [hf.eventually (eventually_lt_nhds hlt)] with φ hφ
    rw [Set.mulIndicator_of_mem hφ, Set.mulIndicator_of_mem hlt]
  · filter_upwards [hf.eventually (eventually_gt_nhds hgt)] with φ hφ
    rw [Set.mulIndicator_of_notMem hφ.le.not_gt, Set.mulIndicator_of_notMem hgt.le.not_gt]

/-- If `p` eventually lies in `S u` exactly when it lies in `S₀`, the multiplicative indicators of
`S u` at `p` tend to that of `S₀`. -/
@[to_additive /-- If `p` eventually lies in `S u` exactly when it lies in `S₀`, the indicators of
`S u` at `p` tend to that of `S₀`. -/]
theorem tendsto_mulIndicator_apply_of_eventually_mem_iff {ι X M : Type*} [One M]
    [TopologicalSpace M] {l : Filter ι} {S : ι → Set X} {S₀ : Set X} {g : X → M} {p : X}
    (h : ∀ᶠ u in l, (p ∈ S u ↔ p ∈ S₀)) :
    Tendsto (fun u ↦ (S u).mulIndicator g p) l (𝓝 (S₀.mulIndicator g p)) :=
  tendsto_const_nhds.congr' (h.mono fun _ hu ↦ Set.mulIndicator_eq_mulIndicator hu.symm rfl)
