/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Intervals
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Algebra.Order.BigOperators.Group.Finset

/-!
# Gaussian binomials as weighted subset sums

The `k`-subsets of `{0, …, n-1}` realize the Gaussian binomial as a finite sum. The exponent
is the sum of the elements minus the staircase sum of `{0, …, k-1}`.

Axiom Math's [`RR_a3` formalization](https://github.com/AxiomMath/RR_a3/blob/a732b1a5e38bba7af39a344ed627f903c79b0ba0/RRA3/solution.lean#L249-L319)
uses the equivalent inversion count for indicator words (statement reference).
-/

public section

open Finset

namespace TauCeti

/-- The Gaussian binomial is the sum of the staircase weights of all size-`k` subsets.
The formula holds for oversized `k`, when the sum is empty. -/
theorem gaussianBinomial_eq_sum_powersetCard {R : Type*} [Semiring R] (q : R) (n k : ℕ) :
    gaussianBinomial q n k =
      ∑ S ∈ (range n).powersetCard k, q ^ ((∑ j ∈ S, j) - k.choose 2) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [gaussianBinomial_eq_zero_of_lt q (Nat.zero_lt_succ k), range_zero,
        powersetCard_eq_empty.mpr (Nat.zero_lt_succ k), sum_empty]
  | succ n ih =>
    rcases k with _ | k
    · simp
    rw [gaussianBinomial_succ_succ', Finset.range_add_one,
      Finset.sum_powersetCard_succ_insert notMem_range_self,
      ih k, ih (k + 1), mul_sum, add_comm]
    refine congrArg (_ + ·) (sum_congr rfl fun S hS ↦ ?_)
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hS
    have hk : k ≤ n := by simpa [hcard] using card_le_card hsub
    have hmin : k.choose 2 ≤ ∑ j ∈ S, j := by
      simpa only [hcard, sum_range_id, Nat.choose_two_right] using S.sum_range_card_le_sum
    have hnS : n ∉ S := notMem_mono hsub notMem_range_self
    have hchoose : (k + 1).choose 2 = k.choose 2 + k := by
      simpa [add_comm] using Nat.choose_succ_succ k 1
    rw [sum_insert hnS, ← pow_add, hchoose]
    congr 1
    omega

end TauCeti
