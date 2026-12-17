/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Filter.Prod
public import Mathlib.Topology.Algebra.Group.ContinuousDiv
public import TauCeti.Topology.Algebra.IsUniformGroup.SeparatedLimits
import Mathlib.Order.Filter.AtTopBot.Basic
import TauCeti.Algebra.BigOperators.Intervals

/-!
# Two-ended limits of telescoping sums over integer intervals

Let `x : ℤ → G` be a sequence in a topological additive group with limits `l` as the index tends
to `-∞` and `u` as it tends to `+∞`. Then the partial sums `∑_{a < j ≤ b} (x j - x (j - 1))` of
its backward differences converge to `u - l` as `a → -∞` and `b → +∞` independently
(`TauCeti.tendsto_sum_Ioc_sub_sub_one`). The two endpoints are not tied together: the limit is
along the product filter `atBot ×ˢ atTop` on pairs `(a, b)`.

Applied to the paths of a process indexed by `ℤ`, this expands the terminal value as the initial
(backward) limit plus the ordered sum of all increments.

More generally, `TauCeti.tendsto_sum_Ioc_of_tendsto_atBot` obtains a two-ended limit when
the lower partial sums define a path at every integer time and this path converges at `+∞`.
Conversely, in a complete uniform additive group, `Filter.Tendsto.exists_tendsto_sum_Ioc_atBot`
constructs such a path from a two-ended limit; no unconditional summability is required.
-/

public section

open Filter Topology Finset

namespace TauCeti

/-- If lower partial sums define a path at every integer time and the path converges,
the ordered two-ended sums converge to the same limit. -/
theorem tendsto_sum_Ioc_of_tendsto_atBot {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] {d g : ℤ → G} {t : G}
    (hg : ∀ j, Tendsto (fun a ↦ ∑ k ∈ Ioc a j, d k) atBot (𝓝 (g j)))
    (ht : Tendsto g atTop (𝓝 t)) :
    Tendsto (fun p : ℤ × ℤ ↦ ∑ k ∈ Ioc p.1 p.2, d k) (atBot ×ˢ atTop) (𝓝 t) := by
  have heq (j : ℤ) (hj : 0 ≤ j) : g j = g 0 + ∑ k ∈ Ioc 0 j, d k := by
    refine tendsto_nhds_unique (hg j) (((hg 0).add_const _).congr' ?_)
    filter_upwards [eventually_le_atBot (0 : ℤ)] with a ha
    exact sum_Ioc_add_sum_Ioc d ha hj
  have hr : Tendsto (fun j ↦ ∑ k ∈ Ioc 0 j, d k) atTop (𝓝 (t - g 0)) := by
    refine (ht.sub_const _).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℤ)] with j hj
    simp only [heq j hj, add_sub_cancel_left]
  have h := ((hg 0).comp tendsto_fst).add (hr.comp tendsto_snd)
  simp only [Function.comp_apply, ← add_sub_assoc, add_sub_cancel_left] at h
  refine h.congr' ?_
  filter_upwards [tendsto_fst.eventually (eventually_le_atBot (0 : ℤ)),
    tendsto_snd.eventually (eventually_ge_atTop (0 : ℤ))] with p ha hb
  exact sum_Ioc_add_sum_Ioc d ha hb

/-- **Two-ended limit of a telescoping sum.** If `x j → l` as `j → -∞` and `x j → u` as
`j → +∞`, then the sums of the backward differences `x j - x (j - 1)` over `a < j ≤ b` converge
to `u - l` as `a → -∞` and `b → +∞` independently. -/
theorem tendsto_sum_Ioc_sub_sub_one {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [ContinuousSub G] (x : ℤ → G) {l u : G} (hl : Tendsto x atBot (𝓝 l))
    (hu : Tendsto x atTop (𝓝 u)) :
    Tendsto (fun t : ℤ × ℤ ↦ ∑ j ∈ Ioc t.1 t.2, (x j - x (j - 1))) (atBot ×ˢ atTop)
      (𝓝 (u - l)) := by
  refine ((hu.comp tendsto_snd).sub (hl.comp tendsto_fst)).congr' ?_
  filter_upwards [tendsto_fst.eventually (eventually_le_atBot 0),
    tendsto_snd.eventually (eventually_ge_atTop 0)] with t ha hb
  exact (sum_Ioc_sub_sub_one x (ha.trans hb)).symm

end TauCeti

/-- An ordered two-ended sum in a complete uniform additive commutative group defines lower
partial sums at every integer time, and these converge to the two-ended sum. -/
theorem Filter.Tendsto.exists_tendsto_sum_Ioc_atBot {G : Type*} [AddCommGroup G] [UniformSpace G]
    [IsUniformAddGroup G] [CompleteSpace G] {d : ℤ → G} {t : G}
    (h : Tendsto (fun p : ℤ × ℤ ↦ ∑ k ∈ Ioc p.1 p.2, d k) (atBot ×ˢ atTop) (𝓝 t)) :
    ∃ g : ℤ → G, (∀ j, Tendsto (fun a ↦ ∑ k ∈ Ioc a j, d k) atBot (𝓝 (g j))) ∧
      Tendsto g atTop (𝓝 t) := by
  have h' : Tendsto (fun p : ℤ × ℤ ↦ (∑ k ∈ Ioc p.1 0, d k) + ∑ k ∈ Ioc 0 p.2, d k)
      (atBot ×ˢ atTop) (𝓝 t) := by
    refine h.congr' ?_
    filter_upwards [tendsto_fst.eventually (eventually_le_atBot 0),
      tendsto_snd.eventually (eventually_ge_atTop 0)] with p ha hb
    exact (sum_Ioc_add_sum_Ioc d ha hb).symm
  obtain ⟨l, r, hl, hr, hlr⟩ := h'.exists_tendsto_add_prod
    (u := fun a : ℤ ↦ ∑ k ∈ Ioc a 0, d k) (v := fun b : ℤ ↦ ∑ k ∈ Ioc 0 b, d k)
  refine ⟨fun j ↦ l + (∑ k ∈ Ioc 0 j, d k) - ∑ k ∈ Ioc j 0, d k, fun j ↦ ?_, ?_⟩
  · refine ((hl.add_const _).sub_const _).congr' ?_
    filter_upwards [eventually_le_atBot (min 0 j)] with a ha
    rcases le_total 0 j with hj | hj
    · simp only [Ioc_eq_empty_of_le hj, sum_empty, sub_zero]
      exact sum_Ioc_add_sum_Ioc d (ha.trans (min_le_left _ _)) hj
    · simp only [Ioc_eq_empty_of_le hj, sum_empty, add_zero]
      exact (sub_eq_iff_eq_add).2 (sum_Ioc_add_sum_Ioc d (ha.trans (min_le_right _ _)) hj).symm
  · rw [← hlr]
    refine (hr.const_add l).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℤ)] with j hj
    simp [Ioc_eq_empty_of_le hj]
