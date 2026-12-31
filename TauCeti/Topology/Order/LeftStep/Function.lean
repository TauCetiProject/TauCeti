/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Set.LinearOrder
public import Mathlib.Topology.Defs.Filter
import TauCeti.Order.Interval.Set.Subdivision
import TauCeti.Topology.Order.GridCell

/-!
# Convergence of left-endpoint step functions

The left value of a function `f` at a point `s` of a linear order is the limit of `f` along `atTop`
on `Iio s`. If `s` has a predecessor, this is the value of `f` at the predecessor, and otherwise it
is the left limit of `f` at `s`. So it is the right notion on an order which may have gaps, such as
`ℕ`.

## Main results

* `TauCeti.tendsto_sum_indicator_Ioc`: for finer and finer grids `a = u 0 ≤ ⋯ ≤ u N = b`, the step
  functions equal to `f (u i)` on the cell `(u i, u (i + 1)]` converge to the left values of `f` at
  every point of `(a, b]`. Here the grids become fine in the sense that every interval `[c, d)` with
  `a ≤ c < d ≤ b` eventually contains a grid point. This does not use a distance, and if `d` covers
  `c`, it means that `c` eventually belongs to the grids.

The function of the left values is left-continuous on `(a, b]`
(`TauCeti.isLeftContinuous_indicator_Ioc_of_tendsto_coe_Iio_atTop`), and it satisfies the norm
bounds of `f` (`TauCeti.norm_le_of_tendsto_coe_Iio_atTop`).
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

variable {κ X E : Type*} [LinearOrder X] {l : Filter κ} {N : κ → ℕ} {u : κ → ℕ → X} {a b : X}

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
  choose j hjN hj hsum using fun k ↦ (hu k).exists_mem_Ioc_sum_indicator_eq (fun i ↦ f (u k i))
    (t := s) (by rwa [h0, hN])
  simp_rw [hsum]
  -- The left end `u k (j k)` of the cell containing `s` tends to `atTop` on `Iio s`.
  exact (tendsto_map'_iff.2 hy).comp <| tendsto_map_coe_Iio_atTop_of_mem_Ioc
    (left_mem_Icc.2 (hs.1.le.trans hs.2)) hu (fun c hc d hd hcd ↦ hfine c d hc.1 hcd hd.2)
    ⟨Ioc_subset_Icc_self hs, hs.1⟩ (.of_forall fun k ↦ ⟨hjN k, hj k⟩)

end TauCeti
