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
    rw [← sum_union (Ioc_disjoint_Ioc_of_le le_rfl), Ioc_union_Ioc_eq_Ioc ha hj]
  have hr : Tendsto (fun j ↦ ∑ k ∈ Ioc 0 j, d k) atTop (𝓝 (t - g 0)) := by
    refine (ht.sub_const _).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℤ)] with j hj
    simp only [heq j hj, add_sub_cancel_left]
  have h := ((hg 0).comp tendsto_fst).add (hr.comp tendsto_snd)
  simp only [Function.comp_apply, ← add_sub_assoc, add_sub_cancel_left] at h
  refine h.congr' ?_
  filter_upwards [tendsto_fst.eventually (eventually_le_atBot (0 : ℤ)),
    tendsto_snd.eventually (eventually_ge_atTop (0 : ℤ))] with p ha hb
  rw [← sum_union (Ioc_disjoint_Ioc_of_le le_rfl), Ioc_union_Ioc_eq_Ioc ha hb]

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
