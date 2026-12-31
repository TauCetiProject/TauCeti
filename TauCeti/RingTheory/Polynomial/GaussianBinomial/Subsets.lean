/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Data.Nat.Choose.Basic

/-!
# Gaussian binomials as weighted subset sums

The `k`-subsets of `{0, …, n-1}` realize the Gaussian binomial as a finite sum. The exponent
is the sum of the elements minus the staircase sum of `{0, …, k-1}`. For subsets `I` of `Fin n` it
can be taken to be the number of inversions of `I`, the pairs `a < b` with `a ∈ I` and `b ∉ I`.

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

/-- The number of pairs `a < b` with `a ∈ I` and `b ∉ I`, for a subset `I` of `Fin n`, is the sum of
the numbers `n - 1 - a` of indices above `a ∈ I`, minus the number of pairs inside `I`. -/
theorem card_filter_lt_mem_notMem_add_choose_two {n : ℕ} (I : Finset (Fin n)) :
    #({p | p.1 < p.2 ∧ p.1 ∈ I ∧ p.2 ∉ I} : Finset (Fin n × Fin n)) + (#I).choose 2 =
      ∑ a ∈ I, (n - 1 - (a : ℕ)) := by
  have hin : ({p ∈ I ×ˢ univ | p.1 < p.2 ∧ p.2 ∈ I} : Finset (Fin n × Fin n)) =
      {p ∈ I ×ˢ I | p.1 < p.2} := by grind
  have hout : ({p ∈ I ×ˢ univ | p.1 < p.2 ∧ p.2 ∉ I} : Finset (Fin n × Fin n)) =
      ({p | p.1 < p.2 ∧ p.1 ∈ I ∧ p.2 ∉ I} : Finset (Fin n × Fin n)) := by grind
  -- the pairs `a < b` with `a ∈ I` are split according to whether `b ∈ I`
  have hsplit := card_filter_add_card_filter_not (s := {p ∈ I ×ˢ (univ : Finset (Fin n)) |
    p.1 < p.2}) (fun p ↦ p.2 ∈ I)
  rw [filter_filter, filter_filter, hin, hout, card_product_filter_lt] at hsplit
  have hcard : #{p ∈ I ×ˢ (univ : Finset (Fin n)) | p.1 < p.2} = ∑ a ∈ I, (n - 1 - (a : ℕ)) := by
    rw [card_filter, sum_product]
    exact sum_congr rfl fun a _ ↦ by rw [← card_filter, filter_lt_eq_Ioi, Fin.card_Ioi]
  omega

/-- Twice the number of pairs `a < b` with `a ∈ I` and `b ∉ I`, for a subset `I` of `Fin n`, is
`#I (n - #I) + ∑_{i ∈ I} (n - 1 - 2 i)`. -/
theorem two_mul_card_filter_lt_mem_notMem {n : ℕ} (I : Finset (Fin n)) :
    2 * (#({p | p.1 < p.2 ∧ p.1 ∈ I ∧ p.2 ∉ I} : Finset (Fin n × Fin n)) : ℤ) =
      #I * (n - #I) + ∑ i ∈ I, ((n : ℤ) - 1 - 2 * i) := by
  have h := congrArg (Nat.cast (R := ℤ)) (card_filter_lt_mem_notMem_add_choose_two I)
  have hsum : ((∑ a ∈ I, (n - 1 - (a : ℕ)) : ℕ) : ℤ) = ∑ a ∈ I, ((n : ℤ) - 1 - a) := by
    push_cast
    exact sum_congr rfl fun a _ ↦ by omega
  have hchoose : (#I : ℤ) ^ 2 = #I + 2 * (#I).choose 2 := by
    exact_mod_cast Nat.sq_eq_add_two_mul_choose_two #I
  rw [hsum, Nat.cast_add, sum_sub_distrib, sum_const, nsmul_eq_mul] at h
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  linear_combination 2 * h + hchoose

/-- The Gaussian binomial counts the `k`-subsets `I` of `Fin n` by their number of inversions, the
pairs `a < b` with `a ∈ I` and `b ∉ I`. -/
theorem gaussianBinomial_eq_sum_pow_card_filter_lt {R : Type*} [Semiring R] (q : R) (n k : ℕ) :
    gaussianBinomial q n k = ∑ I ∈ (univ : Finset (Fin n)).powersetCard k,
      q ^ #({p | p.1 < p.2 ∧ p.1 ∈ I ∧ p.2 ∉ I} : Finset (Fin n × Fin n)) := by
  have hrange : range n =
      (univ : Finset (Fin n)).map (Fin.revPerm.toEmbedding.trans Fin.valEmbedding) := by
    rw [← map_map, map_univ_equiv, Fin.map_valEmbedding_univ, Nat.Iio_eq_range]
  rw [gaussianBinomial_eq_sum_powersetCard, hrange, powersetCard_map, sum_map]
  refine sum_congr rfl fun I hI ↦ ?_
  obtain ⟨-, rfl⟩ := mem_powersetCard.mp hI
  have h := card_filter_lt_mem_notMem_add_choose_two I
  have hsum : ∑ j ∈ I.map (Fin.revPerm.toEmbedding.trans Fin.valEmbedding), j =
      ∑ a ∈ I, (n - 1 - (a : ℕ)) := by
    rw [sum_map]
    exact sum_congr rfl fun a _ ↦ by simp [Fin.val_rev]; omega
  rw [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, hsum, ← h, Nat.add_sub_cancel]

end TauCeti
