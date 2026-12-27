/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Topology.Algebra.Monoid

/-!
# Limits of window sums

The **window sums** of a sequence `f` indexed by `ℕ` are the sums `∑_{j - L ≤ k < j + L} f k` over
the indices near `j`, for a fixed width `L`. In a topological additive commutative monoid, the
window sums of a sequence converging to `c` converge to `(2 L) • c`: for `j ≥ L` the window has
exactly `2 L` terms. For the window sums of a sequence in `ℓᵖ`, see
`TauCeti.Analysis.Normed.Lp.Reindex`.

## Main results

* `Filter.Tendsto.sum_Ico_sub_add`: the limit of the window sums of a convergent sequence.
-/

public section

open Filter Topology

/-- **Limits of window sums.** If `f j → c`, then `∑_{j - L ≤ k < j + L} f k → (2 L) • c`; in
particular the window sums of a null sequence tend to `0`. -/
theorem Filter.Tendsto.sum_Ico_sub_add {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {f : ℕ → M} {c : M} (hf : Tendsto f atTop (𝓝 c)) (L : ℕ) :
    Tendsto (fun j ↦ ∑ k ∈ Finset.Ico (j - L) (j + L), f k) atTop (𝓝 ((2 * L) • c)) := by
  have h : Tendsto (fun j ↦ ∑ i ∈ Finset.range (2 * L), f (j - L + i)) atTop
      (𝓝 (∑ _i ∈ Finset.range (2 * L), c)) :=
    tendsto_finsetSum _ fun i _ ↦ hf.comp <| tendsto_atTop_mono
      (fun j ↦ Nat.le_add_right (j - L) i) (tendsto_sub_atTop_nat L)
  rw [Finset.sum_const, Finset.card_range] at h
  -- For `j ≥ L` the window has the fixed length `2 L`.
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop L] with j hj
  rw [Finset.sum_Ico_eq_sum_range, show j + L - (j - L) = 2 * L by omega]
