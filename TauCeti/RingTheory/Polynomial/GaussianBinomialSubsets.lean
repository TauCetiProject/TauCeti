/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.GaussianBinomial
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Group.Int.Sum
import TauCeti.Algebra.BigOperators.Finset.Powerset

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

private theorem choose_two_le_sum_of_card (s : Finset ℕ) :
    s.card.choose 2 ≤ ∑ j ∈ s, j := by
  let e := (Nat.castOrderEmbedding (α := ℤ)).toEmbedding
  have h := Finset.sum_range_le_sum (s := s.map e) (c := 0)
    (fun z hz ↦ by
      obtain ⟨a, _, rfl⟩ := mem_map.mp hz
      exact Int.natCast_nonneg a)
  simp only [card_map, zero_add, sum_map] at h
  change (∑ j ∈ range s.card, (j : ℤ)) ≤ ∑ j ∈ s, (j : ℤ) at h
  have hn : (∑ j ∈ range s.card, j) ≤ ∑ j ∈ s, j := by
    apply Int.ofNat_le.mp
    push_cast
    exact h
  simpa only [Finset.sum_range_id, Nat.choose_two_right] using hn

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
    have hmin : k.choose 2 ≤ ∑ j ∈ S, j := hcard ▸ choose_two_le_sum_of_card S
    have hnS : n ∉ S := notMem_mono hsub notMem_range_self
    have hchoose : (k + 1).choose 2 = k.choose 2 + k := by
      simpa [add_comm] using Nat.choose_succ_succ k 1
    rw [sum_insert hnS, ← pow_add, hchoose]
    congr 1
    omega

end TauCeti
