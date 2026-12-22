/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Order.Cadlag
import Mathlib.Analysis.Normed.Group.Continuity
import TauCeti.Order.Interval.Set.Subdivision

/-!
# Left values of a function and left-endpoint step functions

The left value of a function `f` at a point `s` of a linear order is the limit of `f` along `atTop`
on `Iio s`. If `s` has a predecessor, this is the value of `f` at the predecessor, and otherwise it
is the left limit of `f` at `s`. So it is the right notion on an order which may have gaps, such as
`ℕ`.

## Main results

* `TauCeti.isLeftContinuous_indicator_Ioc`: the function of the left values of `f` on `(a, b]`,
  extended by `0`, is left-continuous.
* `TauCeti.norm_le_of_tendsto_coe_Iio_atTop`: a bound on the norm of `f` on `[a, b)` also bounds its
  left values on `(a, b]`.
* `MonotoneOn.exists_mem_Ioc_sum_indicator_eq`: a function constant on the cells of a grid takes at
  a point the value given by the cell of this point.
* `TauCeti.tendsto_sum_indicator_Ioc`: for finer and finer grids `a = u 0 ≤ ⋯ ≤ u N = b`, the step
  functions equal to `f (u i)` on the cell `(u i, u (i + 1)]` converge to the left values of `f` at
  every point of `(a, b]`. Here the grids become fine in the sense that every interval `[c, d)` with
  `a ≤ c < d ≤ b` eventually contains a grid point. This does not use a distance, and if `d` covers
  `c`, it means that `c` eventually belongs to the grids.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

variable {κ X E : Type*} [LinearOrder X]

/-- The function `f'` of the left values of a function `f` on `(a, b]`, extended by `0`, is
left-continuous. -/
theorem isLeftContinuous_indicator_Ioc [TopologicalSpace X] [OrderTopology X] [TopologicalSpace E]
    [RegularSpace E] [Zero E] {f f' : X → E} {a b : X}
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))) :
    IsLeftContinuous ((Ioc a b).indicator f') := by
  intro s
  by_cases hs : s ∈ Ioc a b
  · rw [ContinuousWithinAt, indicator_of_mem hs]
    refine (closed_nhds_basis (f' s)).tendsto_right_iff.2 fun U ⟨hU, hUc⟩ ↦ ?_
    have : Nonempty (Iio s) := ⟨⟨a, hs.1⟩⟩
    -- `f` takes values in `U` on `[c, s)`, hence so do its left values on `(c, s)`.
    obtain ⟨c, hc⟩ := mem_atTop_sets.1 (hf' s hs hU)
    filter_upwards [Ioo_mem_nhdsLT (max_lt hs.1 c.property)] with r hr
    have hrc : (c : X) < r := (le_max_right _ _).trans_lt hr.1
    have hrs : r ∈ Ioc a b := ⟨(le_max_left _ _).trans_lt hr.1, hr.2.le.trans hs.2⟩
    have : Nonempty (Iio r) := ⟨⟨c, hrc⟩⟩
    rw [indicator_of_mem hrs]
    refine hUc.mem_of_tendsto (hf' r hrs) ?_
    filter_upwards [eventually_ge_atTop (⟨c, hrc⟩ : Iio r)] with x hx
    exact hc ⟨x, x.property.trans hr.2⟩ hx
  · -- Near `s` on its left, the function vanishes.
    refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun _ ↦ (0 : E))
      continuousWithinAt_const ?_ (indicator_of_notMem hs _)
    obtain hsa | hbs : s ≤ a ∨ b < s := by
      simpa only [mem_Ioc, not_and_or, not_lt, not_le] using hs
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact indicator_of_notMem (fun h : r ∈ Ioc a b ↦ (h.1.trans hr).not_ge hsa) _
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hbs)] with r hr
      exact indicator_of_notMem (fun h : r ∈ Ioc a b ↦ h.2.not_gt hr) _

/-- A bound on the norm of `f` on `[a, b)` also bounds its left values on `(a, b]`. The order may
have gaps. -/
theorem norm_le_of_tendsto_coe_Iio_atTop [SeminormedAddCommGroup E] {f : X → E} {a b s : X} {y : E}
    {C : ℝ} (hC : ∀ x ∈ Ico a b, ‖f x‖ ≤ C) (hs : s ∈ Ioc a b)
    (hy : Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 y)) : ‖y‖ ≤ C := by
  have : Nonempty (Iio s) := ⟨⟨a, hs.1⟩⟩
  refine le_of_tendsto hy.norm ?_
  filter_upwards [eventually_ge_atTop (⟨a, hs.1⟩ : Iio s)] with x hx
  exact hC x ⟨hx, x.property.trans_le hs.2⟩

/-- A point `s` of `(u 0, u N]` lies in exactly one cell `(u i, u (i + 1)]` of the grid `u`, so that
a function which is constant on the cells takes at `s` the value given by that cell. -/
theorem _root_.MonotoneOn.exists_mem_Ioc_sum_indicator_eq [AddCommMonoid E] {N : ℕ} {u : ℕ → X}
    (hu : MonotoneOn u (Iic N)) (y : ℕ → E) {s : X} (hs : s ∈ Ioc (u 0) (u N)) :
    ∃ i < N, s ∈ Ioc (u i) (u (i + 1)) ∧
      ∑ j ∈ Finset.range N, (Ioc (u j) (u (j + 1))).indicator (fun _ ↦ y j) s = y i := by
  obtain ⟨i, hiN, hi⟩ := exists_lt_mem_Ioc_of_mem_Ioc hs
  refine ⟨i, hiN, hi, ?_⟩
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hiN) fun j hj hji ↦
    indicator_of_notMem (hu.notMem_Ioc_of_mem_Ioc_of_ne (Finset.mem_range.1 hj) hiN hji hi) _,
    indicator_of_mem hi]

variable {l : Filter κ} {N : κ → ℕ} {u : κ → ℕ → X} {a b : X}

/-- **Left-endpoint step functions converge to the left values.** Let the grids `u k` of `[a, b]`
become fine, and let `y` be the limit of `f` along `atTop` on `Iio s`, where `s ∈ (a, b]`. Then the
values at `s` of the functions equal to `f (u k i)` on `(u k i, u k (i + 1)]` converge to `y`. -/
theorem tendsto_sum_indicator_Ioc [AddCommMonoid E] [TopologicalSpace E] {f : X → E} {y : E}
    {s : X} (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (h0 : ∀ k, u k 0 = a)
    (hN : ∀ k, u k (N k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico c d)
    (hs : s ∈ Ioc a b) (hy : Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 y)) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k),
      (Ioc (u k i) (u k (i + 1))).indicator (fun _ ↦ f (u k i)) s) l (𝓝 y) := by
  refine fun U hU ↦ mem_map.2 ?_
  have : Nonempty (Iio s) := ⟨⟨a, hs.1⟩⟩
  obtain ⟨c, hc⟩ := mem_atTop_sets.1 (hy hU)
  filter_upwards [hfine (max a c) s (le_max_left _ _) (max_lt hs.1 c.property) hs.2]
    with k ⟨j, hjN, hj⟩
  obtain ⟨i, hiN, hi, hsum⟩ := (hu k).exists_mem_Ioc_sum_indicator_eq (fun i ↦ f (u k i))
    (s := s) (by rwa [h0, hN])
  -- The grid point `u k j ∈ [c, s)` is at most the left end `u k i` of the cell containing `s`.
  have hji : j ≤ i := not_lt.1 fun h ↦
    (hi.2.trans (hu k (mem_Iic.2 hiN) (mem_Iic.2 hjN) h)).not_gt hj.2
  rw [mem_preimage, hsum]
  exact hc ⟨u k i, hi.1⟩ (((le_max_right _ _).trans hj.1).trans
    (hu k (mem_Iic.2 hjN) (mem_Iic.2 hiN.le) hji))

end TauCeti
