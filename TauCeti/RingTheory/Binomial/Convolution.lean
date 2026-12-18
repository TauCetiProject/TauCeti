/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.RingTheory.Binomial
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Signed and subset-weighted binomial convolutions

Signed and subset-weighted Vandermonde convolutions evaluate the coefficients
of skew-symmetry and fixed-depth Leibniz expansions.

`sum_range_choose_smul_single_nat_mul_shift` shifts a binomial-weighted
Finsupp sum, including its zero endpoint.
`sum_range_succ_mul_choose_succ_smul_single_add` combines the successor-weighted
sum with an unshifted scalar multiple. The left and right derivative descent
proofs use these helpers to cancel derivative relations before lifting the
raw mode bracket to the mode quotient.

Popov formalized the source; Leonardo Rastelli supplied its informal mathematics.
-/

public section

namespace TauCeti.Ring

variable {R : Type*} [CommRing R] [BinomialRing R]

/-- Signed Vandermonde convolution with a moving upper binomial argument. -/
theorem sum_antidiagonal_neg_one_pow_choose_mul_choose (m k : R) (l : ℕ) :
    (∑ ij ∈ Finset.antidiagonal l, (-1 : R) ^ ij.1 * _root_.Ring.choose m ij.1 *
      _root_.Ring.choose (m + k - ij.1) ij.2) = _root_.Ring.choose k l := by
  have hn (x : R) (n : ℕ) : _root_.Ring.choose x n =
      (-1 : R) ^ n * _root_.Ring.choose (-x + n - 1) n := by
    simpa only [neg_neg, Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast] using
      _root_.Ring.choose_neg (-x) n
  calc
    _ = (-1 : R) ^ l * ∑ ij ∈ Finset.antidiagonal l,
        _root_.Ring.choose m ij.1 * _root_.Ring.choose ((l : R) - m - k - 1) ij.2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      have hl : ij.1 + ij.2 = l := Finset.mem_antidiagonal.mp hij
      rw [hn (m + k - ij.1) ij.2,
        -- Cast the antidiagonal equation to make this upper argument independent of the pair.
        -- The explicit equality gives Vandermonde the same fixed argument in every summand.
        show -(m + k - ij.1) + ij.2 - 1 = (l : R) - m - k - 1 by
          have h : (ij.1 : R) + ij.2 = l := by
            simpa only [Nat.cast_add] using congrArg (fun n : ℕ ↦ (n : R)) hl
          rw [← h]
          ring]
      -- Put the two sign powers together so pow_add can replace them by the total depth.
      -- This equality only reassociates the scalar factors before that rewrite.
      rw [show (-1 : R) ^ ij.1 * _root_.Ring.choose m ij.1 *
          ((-1 : R) ^ ij.2 * _root_.Ring.choose ((l : R) - m - k - 1) ij.2) =
          ((-1 : R) ^ ij.1 * (-1 : R) ^ ij.2) *
            (_root_.Ring.choose m ij.1 * _root_.Ring.choose ((l : R) - m - k - 1) ij.2) by ring,
        ← pow_add, hl]
    _ = (-1 : R) ^ l * _root_.Ring.choose ((l : R) - k - 1) l := by
      rw [← _root_.Ring.add_choose_eq l (Commute.all m ((l : R) - m - k - 1))]
      congr 2
      ring
    _ = _root_.Ring.choose k l := by
      rw [hn k l]
      congr 2
      ring

/-- Vandermonde convolution weighted by the binomial coefficient of a subset. -/
theorem sum_antidiagonal_choose_mul_choose_mul_choose (m k : R) (s t : ℕ) (ht : t ≤ s) :
    (∑ ij ∈ Finset.antidiagonal s,
      _root_.Ring.choose m ij.1 * _root_.Ring.choose k ij.2 *
        _root_.Ring.choose (ij.1 : R) t) =
      _root_.Ring.choose m t * _root_.Ring.choose (m + k - t) (s - t) := by
  classical
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ _root_.Ring.choose m i * _root_.Ring.choose k j * _root_.Ring.choose (i : R) t) s]
  -- Use t <= s to split the range at t, matching sum_range_add exactly.
  -- The terms before t then vanish by the subset binomial coefficient.
  rw [show s.succ = t + (s - t + 1) by omega, Finset.sum_range_add]
  rw [Finset.sum_eq_zero (fun i hi ↦ by
    rw [_root_.Ring.choose_natCast, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi),
      Nat.cast_zero, mul_zero]), zero_add]
  have he (i : ℕ) : _root_.Ring.choose m (t + i) * _root_.Ring.choose ((t + i : ℕ) : R) t =
      _root_.Ring.choose m t * _root_.Ring.choose (m - t) i := by
    have h := _root_.Ring.choose_smul_choose m (n := t + i) (k := t) (by omega)
    rw [nsmul_eq_mul, Nat.add_sub_cancel_left] at h
    rw [_root_.Ring.choose_natCast, mul_comm]
    exact h
  rw [Finset.sum_congr rfl (fun i _ ↦ by
    have hsi : s - (t + i) = s - t - i := by omega
    -- Group the two choose factors from he i so that its rewrite matches a subexpression.
    -- The remaining factor is unchanged; the equality only rearranges multiplication.
    rw [hsi, show _root_.Ring.choose m (t + i) * _root_.Ring.choose k (s - t - i) *
      _root_.Ring.choose ((t + i : ℕ) : R) t =
        (_root_.Ring.choose m (t + i) * _root_.Ring.choose ((t + i : ℕ) : R) t) *
          _root_.Ring.choose k (s - t - i) by ring, he i, mul_assoc])]
  rw [← Finset.mul_sum, ← Nat.succ_eq_add_one,
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ _root_.Ring.choose (m - t) i * _root_.Ring.choose k j) (s - t)]
  rw [← _root_.Ring.add_choose_eq (s - t) (Commute.all (m - t) k)]
  congr 2
  ring

/-- Shift the finite binomial-weighted derivative sum by one, including its zero endpoint. -/
theorem sum_range_choose_smul_single_nat_mul_shift
    {V : Type*} [AddCommMonoid V] [Module R V]
    (m k : ℤ) (f : ℤ → V) (N : ℕ) :
    (∑ i ∈ Finset.range (N + 1), _root_.Ring.choose (m : R) i •
      Finsupp.single (m + k - i) ((i : R) • f ((i : ℤ) - 1))) =
      ∑ i ∈ Finset.range N,
        (((i : R) + 1) * _root_.Ring.choose (m : R) (i + 1)) •
          Finsupp.single (m + k - i - 1) (f (i : ℤ)) := by
  classical
  rw [Finset.sum_range_succ' (fun i ↦ _root_.Ring.choose (m : R) i •
    Finsupp.single (m + k - i) ((i : R) • f ((i : ℤ) - 1))) N]
  simp only [Nat.cast_zero, zero_smul, Finsupp.single_zero, smul_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Finsupp.smul_single, smul_smul]
  push_cast
  rw [sub_add_eq_sub_sub, add_sub_cancel_right]
  congr 2
  ring

/-- Combine a successor-weighted binomial sum with a scalar multiple of the unshifted sum. -/
theorem sum_range_succ_mul_choose_succ_smul_single_add
    {V : Type*} [AddCommMonoid V] [Module R V]
    (m k : ℤ) (f : ℕ → V) (N : ℕ) (hN : f N = 0) :
    (∑ i ∈ Finset.range N, (((i : R) + 1) * _root_.Ring.choose (m : R) (i + 1)) •
      Finsupp.single (m + k - i - 1) (f i)) +
      (k : R) • (∑ i ∈ Finset.range (N + 1), _root_.Ring.choose (m : R) i •
        Finsupp.single (m + k - i - 1) (f i)) =
      ∑ i ∈ Finset.range (N + 1), _root_.Ring.choose (m : R) i •
        ((m + k - i : ℤ) : R) • Finsupp.single (m + k - i - 1) (f i) := by
  classical
  rw [Finset.sum_range_succ, hN, Finsupp.single_zero, smul_zero, add_zero,
    Finset.sum_range_succ, hN, Finsupp.single_zero, smul_zero, smul_zero, add_zero,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [succ_mul_choose_succ, smul_smul, smul_smul, ← add_smul]
  congr 1
  push_cast
  have hchoose := choose_mul_add_one_eq (m - 1 : R) i
  simp only [sub_add_cancel] at hchoose
  calc
    (m : R) * _root_.Ring.choose ((m : R) - 1) i +
        (k : R) * _root_.Ring.choose (m : R) i =
      _root_.Ring.choose (m - 1 : R) i * (m : R) +
        _root_.Ring.choose (m : R) i * (k : R) := by ring
    _ = _root_.Ring.choose (m : R) i * ((m : R) - (i : R)) +
        _root_.Ring.choose (m : R) i * (k : R) := by rw [hchoose]
    _ = _root_.Ring.choose (m : R) i * ((m : R) + (k : R) - (i : R)) := by ring

end TauCeti.Ring
