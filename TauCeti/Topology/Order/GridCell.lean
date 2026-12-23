/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Order.Basic
import TauCeti.Order.Interval.Set.Subdivision

/-!
# The cells of finer and finer grids

Let `u k 0 ≤ u k 1 ≤ ⋯ ≤ u k (N k)`, for `k` in an index type with a filter `l`, be finite grids in
a linear order. They become fine on `[a, t]` along `l` if, for all `b < c` in `[a, t]`, the grid
eventually has a point in `[b, c)`. This condition does not use a distance. If the order has gaps,
it says that the grid eventually contains every point of `[a, t)` with an immediate successor.

This file describes the cells `(u k j, u k (j + 1)]` of such grids that contain a given time
`s ∈ (a, t]`. Their left endpoints tend to `atTop` in `Set.Iio s`, their right endpoints converge to
`s` from the right, and distinct times eventually lie in distinct cells. It also computes the limit
of sums over all the cells of the grids.

## Main results

* `TauCeti.exists_forall_lt_and_forall_mem_Ioc`: every time in `(a, t]` lies in a cell of each grid.
* `TauCeti.tendsto_atTop_Iio_of_mem_Ioc`: the left endpoint of the cell containing `s` tends to
  `atTop` in `Set.Iio s`. If `s` has an immediate predecessor, it is eventually that predecessor.
* `TauCeti.tendsto_nhdsGE_of_mem_Ioc`: the right endpoint of the cell containing `s` converges to
  `s` from the right.
* `TauCeti.eventually_injOn_of_mem_Ioc`: finitely many distinct times eventually lie in distinct
  cells.
* `TauCeti.tendsto_sum_image_of_mem_Ioc`: if the terms at the cells containing a given time
  converge, then so do the sums of the terms over the cells that meet a finite set of times.
* `TauCeti.tendsto_sum_range_of_forall_exists_finset`: a sum over the cells of finer and finer grids
  converges to a series, if the terms at the cells containing a given time converge and the terms at
  the cells away from a finite set are negligible compared with a bounded sum.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

variable {X κ : Type*} [LinearOrder X] {l : Filter κ} {u : κ → ℕ → X} {N : κ → ℕ} {a t : X}

/-- For grids from `a` to `t`, one can choose for every time in `(a, t]` a cell of each grid that
contains it. -/
theorem exists_forall_lt_and_forall_mem_Ioc (hua : ∀ k, u k 0 = a) (hut : ∀ k, u k (N k) = t) :
    ∃ J : Ioc a t → κ → ℕ, (∀ s k, J s k < N k) ∧
      ∀ s k, (s : X) ∈ Ioc (u k (J s k)) (u k (J s k + 1)) := by
  have hex (s : Ioc a t) (k : κ) : ∃ j < N k, (s : X) ∈ Ioc (u k j) (u k (j + 1)) :=
    exists_lt_mem_Ioc_of_mem_Ioc (by rw [hua, hut]; exact s.property)
  choose J hJN hJ using hex
  exact ⟨J, hJN, hJ⟩

/-- If the grids become fine, the left endpoint of the cell containing a time `s` tends to `atTop`
in `Set.Iio s`: it is eventually at least any given time before `s`. If `s` has an immediate
predecessor, the left endpoint is therefore eventually equal to it. -/
theorem tendsto_atTop_Iio_of_mem_Ioc
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k)))
    (hmesh : ∀ b c, a ≤ b → b < c → c ≤ t → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico b c)
    {s : X} (hs : s ∈ Ioc a t) {j : κ → ℕ} (hjN : ∀ k, j k < N k)
    (hj : ∀ k, s ∈ Ioc (u k (j k)) (u k (j k + 1))) :
    Tendsto (fun k ↦ (⟨u k (j k), (hj k).1⟩ : Iio s)) l atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [hmesh (max a b) s (le_max_left _ _) (max_lt hs.1 b.property) hs.2]
    with k ⟨i, hi, hbi, his⟩
  have hij : i ≤ j k := Nat.le_of_lt_succ ((hu k).reflect_lt hi (hjN k) (his.trans_le (hj k).2))
  exact Subtype.coe_le_coe.1 ((le_max_right a _).trans (hbi.trans (hu k hi (hjN k).le hij)))

/-- If the grids become fine, the right endpoint of the cell containing a time `s` converges to `s`
from the right. -/
theorem tendsto_nhdsGE_of_mem_Ioc [TopologicalSpace X] [OrderTopology X]
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (hut : ∀ k, u k (N k) = t)
    (hmesh : ∀ b c, a ≤ b → b < c → c ≤ t → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico b c)
    {s : X} (hs : s ∈ Ioc a t) {j : κ → ℕ} (hjN : ∀ k, j k < N k)
    (hj : ∀ k, s ∈ Ioc (u k (j k)) (u k (j k + 1))) :
    Tendsto (fun k ↦ u k (j k + 1)) l (𝓝[≥] s) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun b hb ↦ .of_forall fun k ↦
    hb.trans_le (hj k).2, fun c hc ↦ ?_⟩, .of_forall fun k ↦ (hj k).2⟩
  have hle k : u k (j k + 1) ≤ t := hut k ▸ hu k (hjN k) self_mem_Iic (hjN k)
  rcases hs.2.eq_or_lt with rfl | hst
  · exact .of_forall fun k ↦ (hle k).trans_lt hc
  filter_upwards [hmesh s (min c t) hs.1.le (lt_min hc hst) (min_le_right _ _)]
    with k ⟨i, hi, hsi, hic⟩
  have hij : j k < i := (hu k).reflect_lt (hjN k).le hi ((hj k).1.trans_le hsi)
  exact (hu k (hjN k) hi hij).trans_lt (hic.trans_le (min_le_left _ _))

/-- If the grids become fine, finitely many distinct times eventually lie in distinct cells. -/
theorem eventually_injOn_of_mem_Ioc
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k)))
    (hmesh : ∀ b c, a ≤ b → b < c → c ≤ t → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico b c)
    {J : Ioc a t → κ → ℕ} (hJN : ∀ s k, J s k < N k)
    (hJ : ∀ s k, (s : X) ∈ Ioc (u k (J s k)) (u k (J s k + 1))) (S : Finset (Ioc a t)) :
    ∀ᶠ k in l, InjOn (J · k) S := by
  have hlt (s s' : Ioc a t) (hss' : s < s') : ∀ᶠ k in l, J s k < J s' k := by
    filter_upwards [hmesh s s' s.property.1.le hss' s'.property.2] with k ⟨i, hi, hsi, his'⟩
    -- A grid point in `[s, s')` separates the two cells.
    exact ((hu k).reflect_lt (hJN s k).le hi ((hJ s k).1.trans_le hsi)).trans_le
      (Nat.le_of_lt_succ ((hu k).reflect_lt hi (hJN s' k) (his'.trans_le (hJ s' k).2)))
  have hne : ∀ᶠ k in l, ∀ s ∈ S, ∀ s' ∈ S, s < s' → J s k < J s' k :=
    (Finset.eventually_all S).2 fun s _ ↦ (Finset.eventually_all S).2 fun s' _ ↦
      eventually_imp_distrib_left.2 (hlt s s')
  filter_upwards [hne] with k hk s hs s' hs' h
  rcases lt_trichotomy s s' with hss' | hss' | hss'
  · exact absurd h (hk s hs s' hs' hss').ne
  · exact hss'
  · exact absurd h (hk s' hs' s hs hss').ne'

/-- Let the grids become fine, and let `φ k i` be terms indexed by their cells such that the term at
the cell containing `s` converges to `ψ s`, for every `s`. Then for every finite set `S` of times,
the sum of the terms over the cells that meet `S` converges to `∑ s ∈ S, ψ s`. -/
theorem tendsto_sum_image_of_mem_Ioc {G : Type*} [AddCommMonoid G] [TopologicalSpace G]
    [ContinuousAdd G] (hu : ∀ k, MonotoneOn (u k) (Iic (N k)))
    (hmesh : ∀ b c, a ≤ b → b < c → c ≤ t → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico b c)
    {J : Ioc a t → κ → ℕ} (hJN : ∀ s k, J s k < N k)
    (hJ : ∀ s k, (s : X) ∈ Ioc (u k (J s k)) (u k (J s k + 1)))
    {φ : κ → ℕ → G} {ψ : Ioc a t → G} (hφ : ∀ s, Tendsto (fun k ↦ φ k (J s k)) l (𝓝 (ψ s)))
    (S : Finset (Ioc a t)) :
    Tendsto (fun k ↦ ∑ i ∈ S.image (J · k), φ k i) l (𝓝 (∑ s ∈ S, ψ s)) := by
  refine (tendsto_finsetSum S fun s _ ↦ hφ s).congr' ?_
  filter_upwards [eventually_injOn_of_mem_Ioc hu hmesh hJN hJ S] with k hk
  exact (Finset.sum_image hk).symm

/-- **Sums over the cells of finer and finer grids.** Let `u k 0 ≤ ⋯ ≤ u k (N k)` be grids from `a`
to `t` which become fine along `l`, and let `φ k i` be a term attached to the cell
`(u k i, u k (i + 1)]`. Assume that

* for every `s ∈ (a, t]`, the terms at the cells containing `s` converge to `ψ s`, and `ψ` is
  summable;
* for every `ε > 0` there is a finite set of times such that the terms at the cells that do not meet
  it are bounded by `ε * w k i`, where the sums of the weights `w k i ≥ 0` stay bounded.

Then `∑ i < N k, φ k i` converges to `∑' s, ψ s`. -/
theorem tendsto_sum_range_of_forall_exists_finset {G : Type*} [SeminormedAddCommGroup G]
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (hua : ∀ k, u k 0 = a) (hut : ∀ k, u k (N k) = t)
    (hmesh : ∀ b c, a ≤ b → b < c → c ≤ t → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico b c)
    {φ : κ → ℕ → G} {ψ : Ioc a t → G} (hψ : Summable ψ)
    (hφ : ∀ (s : Ioc a t) (j : κ → ℕ), (∀ k, j k < N k) →
      (∀ k, (s : X) ∈ Ioc (u k (j k)) (u k (j k + 1))) →
        Tendsto (fun k ↦ φ k (j k)) l (𝓝 (ψ s)))
    {w : κ → ℕ → ℝ} (hw : ∀ k i, 0 ≤ w k i) {C : ℝ}
    (hC : ∀ᶠ k in l, ∑ i ∈ Finset.range (N k), w k i ≤ C)
    (hφw : ∀ ε > 0, ∃ P : Finset (Ioc a t), ∀ k, ∀ i < N k,
      (∀ s ∈ P, (s : X) ∉ Ioc (u k i) (u k (i + 1))) → ‖φ k i‖ ≤ ε * w k i) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k), φ k i) l (𝓝 (∑' s, ψ s)) := by
  classical
  obtain ⟨J, hJN, hJ⟩ := exists_forall_lt_and_forall_mem_Ioc hua hut
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨P, hP⟩ := hφw (ε / 3 / (|C| + 1)) (by positivity)
  obtain ⟨F, hF⟩ := eventually_atTop.1
    (hψ.hasSum.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 3)))
  -- The cells meeting `P ∪ F` give almost the whole series, and the others are negligible.
  have hS := Metric.tendsto_nhds.1 (tendsto_sum_image_of_mem_Ioc hu hmesh hJN hJ
    (fun s ↦ hφ s _ (hJN s) (hJ s)) (P ∪ F)) (ε / 3) (by positivity)
  filter_upwards [hS, hC] with k hSk hCk
  set I := (P ∪ F).image (J · k)
  have hI : I ⊆ Finset.range (N k) := Finset.image_subset_iff.2 fun s _ ↦
    Finset.mem_range.2 (hJN s k)
  have hrest : ‖∑ i ∈ Finset.range (N k) \ I, φ k i‖ < ε / 3 := by
    calc ‖∑ i ∈ Finset.range (N k) \ I, φ k i‖
        ≤ ∑ i ∈ Finset.range (N k) \ I, ε / 3 / (|C| + 1) * w k i := by
          refine norm_sum_le_of_le _ fun i hi ↦ ?_
          obtain ⟨hiN, hiI⟩ := Finset.mem_sdiff.1 hi
          have hiN := Finset.mem_range.1 hiN
          refine hP k i hiN fun s hs ↦ (hu k).notMem_Ioc_of_mem_Ioc_of_ne hiN (hJN s k) ?_ (hJ s k)
          rintro rfl
          exact hiI (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hs))
      _ ≤ ε / 3 / (|C| + 1) * C := by
          rw [← Finset.mul_sum]
          gcongr
          exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            fun i _ _ ↦ hw k i).trans hCk
      _ < ε / 3 := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          gcongr
          exact (le_abs_self C).trans_lt (lt_add_one _)
  have hsum := hF (P ∪ F) Finset.subset_union_right
  rw [← Finset.sum_sdiff hI, dist_eq_norm, add_sub_assoc]
  calc _ ≤ ‖∑ i ∈ Finset.range (N k) \ I, φ k i‖ + dist (∑ i ∈ I, φ k i) (∑' s, ψ s) := by
        rw [dist_eq_norm]; exact norm_add_le _ _
    _ ≤ _ + (dist (∑ i ∈ I, φ k i) (∑ s ∈ P ∪ F, ψ s) + dist (∑ s ∈ P ∪ F, ψ s) (∑' s, ψ s)) := by
        gcongr; exact dist_triangle _ _ _
    _ < ε / 3 + (ε / 3 + ε / 3) := by gcongr
    _ = ε := by ring

end TauCeti
