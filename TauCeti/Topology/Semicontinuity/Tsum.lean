/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Lower semicontinuity of the sum of a series

The sum of a pointwise summable series of nonnegative lower semicontinuous functions with values
in a linearly ordered topological additive monoid, such as `ℝ`, is lower semicontinuous
(`TauCeti.lowerSemicontinuous_tsum_of_nonneg`): it is the supremum of the partial sums. Mathlib
proves this for functions with values in `ℝ≥0∞` (`lowerSemicontinuous_tsum`).
-/

public section

open Filter Topology

namespace TauCeti

/-- The sum of a pointwise summable series of nonnegative lower semicontinuous functions with values
in a linearly ordered topological additive monoid is lower semicontinuous. -/
theorem lowerSemicontinuous_tsum_of_nonneg {X ι γ : Type*} [TopologicalSpace X]
    [AddCommMonoid γ] [LinearOrder γ] [IsOrderedAddMonoid γ] [TopologicalSpace γ]
    [OrderTopology γ] [ContinuousAdd γ] {f : ι → X → γ}
    (hf : ∀ i, LowerSemicontinuous (f i)) (h0 : ∀ i x, 0 ≤ f i x)
    (hs : ∀ x, Summable fun i => f i x) : LowerSemicontinuous fun x => ∑' i, f i x := by
  intro x t ht
  obtain ⟨s, hst⟩ := (Filter.Tendsto.eventually (hs x).hasSum (lt_mem_nhds ht)).exists
  filter_upwards [lowerSemicontinuous_sum (a := s) (fun i _ => hf i) x t hst] with y hy
  exact hy.trans_le ((hs y).sum_le_tsum s fun i _ => h0 i y)

end TauCeti
