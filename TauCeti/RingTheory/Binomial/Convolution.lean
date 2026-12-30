/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.RingTheory.Binomial

/-!
# Signed and subset-weighted binomial convolutions

Signed and subset-weighted Vandermonde convolutions evaluate the coefficients
of skew-symmetry and fixed-depth Leibniz expansions.

Popov formalized the source; Leonardo Rastelli supplied its informal mathematics.

## Main results

* `TauCeti.Ring.neg_one_pow_mul_sum_antidiagonal_choose_mul_choose`: upper-negated Vandermonde.
* `TauCeti.Ring.sum_antidiagonal_neg_one_pow_choose_mul_choose`: signed Vandermonde with a
  moving upper argument over an antidiagonal.
* `TauCeti.Ring.sum_range_choose_mul_negOnePow_choose`: the integer signed convolution used by
  skew-symmetry calculations.
* `TauCeti.Ring.sum_antidiagonal_choose_mul_choose_mul_choose`: subset-weighted Vandermonde.
-/

public section

namespace TauCeti.Ring

variable {R : Type*} [CommRing R] [BinomialRing R]

/-- Upper-negated Vandermonde convolution over a binomial ring. -/
theorem neg_one_pow_mul_sum_antidiagonal_choose_mul_choose (m k : R) (l : ℕ) :
    (-1 : R) ^ l * ∑ ij ∈ Finset.antidiagonal l,
      _root_.Ring.choose m ij.1 * _root_.Ring.choose ((l : R) - m - k - 1) ij.2 =
      _root_.Ring.choose k l := by
  have hn : _root_.Ring.choose k l =
      (-1 : R) ^ l * _root_.Ring.choose (-k + l - 1) l := by
    simpa only [neg_neg, Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast] using
      _root_.Ring.choose_neg (-k) l
  rw [← _root_.Ring.add_choose_eq l (Commute.all m ((l : R) - m - k - 1)), hn]
  congr 2
  ring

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
    _ = _root_.Ring.choose k l :=
      neg_one_pow_mul_sum_antidiagonal_choose_mul_choose m k l

/-- A signed Vandermonde convolution for integer binomial coefficients. -/
theorem sum_range_choose_mul_negOnePow_choose (d e : ℤ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), _root_.Ring.choose e k * ((m : ℤ).negOnePow *
      _root_.Ring.choose ((m : ℤ) - d - e) (m - k) : ℤ) =
      _root_.Ring.choose (d - 1) m := by
  have h := neg_one_pow_mul_sum_antidiagonal_choose_mul_choose (R := ℤ) e (d - 1) m
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ _root_.Ring.choose e i * _root_.Ring.choose ((m : ℤ) - e - (d - 1) - 1) j) m,
    Nat.succ_eq_add_one] at h
  calc
    _ = (-1 : ℤ) ^ m * ∑ k ∈ Finset.range (m + 1),
        _root_.Ring.choose e k * _root_.Ring.choose ((m : ℤ) - d - e) (m - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Int.cast_negOnePow_natCast (R := ℤ)]
      simp only [Int.cast_id]
      ring
    _ = _root_.Ring.choose (d - 1) m := by
      simpa only [show (m : ℤ) - e - (d - 1) - 1 = (m : ℤ) - d - e by ring] using h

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

/-- Signed Vandermonde convolution weighted by a shifted binomial coefficient:
`∑_{i + j = l} (-1)ⁱ (k choose i) (k - i choose q) (k - i + m - q choose j) = (k choose q) (m choose l)`. -/
theorem sum_antidiagonal_neg_one_pow_choose_mul_choose_sub_mul_choose (k m : R) (l q : ℕ) :
    (∑ ij ∈ Finset.antidiagonal l,
      (-1 : R) ^ ij.1 * _root_.Ring.choose k ij.1 * _root_.Ring.choose (k - ij.1) q *
        _root_.Ring.choose (k - ij.1 + m - q) ij.2) =
      _root_.Ring.choose k q * _root_.Ring.choose m l := by
  rw [← sum_antidiagonal_neg_one_pow_choose_mul_choose (k - q) m l, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  have hc : _root_.Ring.choose k ij.1 * _root_.Ring.choose (k - ij.1) q =
      _root_.Ring.choose k q * _root_.Ring.choose (k - q) ij.1 := by
    have h₁ := (_root_.Ring.choose_smul_choose k (Nat.le_add_right ij.1 q)).symm
    have h₂ := (_root_.Ring.choose_smul_choose k (Nat.le_add_right q ij.1)).symm
    simp only [Nat.add_sub_cancel_left] at h₁ h₂
    rw [h₁, h₂, Nat.add_comm q ij.1, Nat.choose_symm_add]
  rw [show k - (ij.1 : R) + m - q = (k - q) + m - ij.1 by ring,
    show (-1 : R) ^ ij.1 * _root_.Ring.choose k ij.1 * _root_.Ring.choose (k - ij.1) q *
        _root_.Ring.choose (k - q + m - ij.1) ij.2 =
      (-1 : R) ^ ij.1 * (_root_.Ring.choose k ij.1 * _root_.Ring.choose (k - ij.1) q) *
        _root_.Ring.choose (k - q + m - ij.1) ij.2 by ring, hc]
  ring

/-- Reindexing a double binomial sum over `i + j = l` and `q < K` by `p = i + q` and applying
the signed Vandermonde convolution. -/
theorem sum_antidiagonal_sum_range_choose_mul_choose_sub_smul {M : Type*} [AddCommGroup M]
    [Module R M] (l K : ℕ) (k m : R) (T : ℕ → M) (hT : ∀ p, K ≤ p → T p = 0) :
    (∑ ij ∈ Finset.antidiagonal l, ∑ q ∈ Finset.range K,
      ((-1 : R) ^ q * _root_.Ring.choose k ij.1 * _root_.Ring.choose (k - ij.1) q *
        _root_.Ring.choose (m + q) ij.2) • T (ij.1 + q)) =
      ∑ p ∈ Finset.range K,
        ((-1 : R) ^ p * _root_.Ring.choose k p * _root_.Ring.choose m l) • T p := by
  have hshift : ∀ ij ∈ Finset.antidiagonal l, ∑ q ∈ Finset.range K,
      ((-1 : R) ^ q * _root_.Ring.choose k ij.1 * _root_.Ring.choose (k - ij.1) q *
        _root_.Ring.choose (m + q) ij.2) • T (ij.1 + q) =
      ∑ p ∈ Finset.range K, ((-1 : R) ^ p * _root_.Ring.choose k p *
        ((-1 : R) ^ ij.1 * _root_.Ring.choose (p : R) ij.1 *
          _root_.Ring.choose (p + m - ij.1) ij.2)) • T p := by
    rintro ⟨i, j⟩ _
    let g : ℕ → M := fun p ↦ ((-1 : R) ^ p * _root_.Ring.choose k p *
      ((-1 : R) ^ i * _root_.Ring.choose (p : R) i *
        _root_.Ring.choose ((p : R) + m - i) j)) • T p
    have h₁ : ∑ p ∈ Finset.range (i + K), g p = ∑ p ∈ Finset.range K, g p :=
      (Finset.sum_subset (Finset.range_mono (Nat.le_add_left K i)) fun p _ hp ↦ by
        simp [g, hT p (by simpa using hp)]).symm
    rw [Finset.sum_range_add, Finset.sum_eq_zero fun p hp ↦ by
      simp [g, _root_.Ring.choose_natCast, Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hp)],
      zero_add] at h₁
    refine Eq.trans (Finset.sum_congr rfl fun q _ ↦ ?_) h₁
    have hs : (-1 : R) ^ i * (-1 : R) ^ i = 1 := by simp [← mul_pow]
    have hc : _root_.Ring.choose k i * _root_.Ring.choose (k - i) q =
        ((i + q).choose i : R) * _root_.Ring.choose k (i + q) := by
      simpa [nsmul_eq_mul] using (_root_.Ring.choose_smul_choose k (Nat.le_add_right i q)).symm
    simp only [g]
    rw [_root_.Ring.choose_natCast, show ((i + q : ℕ) : R) + m - i = m + q by push_cast; ring]
    congr 1
    calc
      (-1 : R) ^ q * _root_.Ring.choose k i * _root_.Ring.choose (k - i) q *
          _root_.Ring.choose (m + q) j
        = (-1 : R) ^ q * (_root_.Ring.choose k i * _root_.Ring.choose (k - i) q) *
            _root_.Ring.choose (m + q) j := by ring
      _ = (-1 : R) ^ q * (((i + q).choose i : R) * _root_.Ring.choose k (i + q)) *
            _root_.Ring.choose (m + q) j := by rw [hc]
      _ = ((-1 : R) ^ i * (-1 : R) ^ i) * ((-1 : R) ^ q * ((i + q).choose i : R) *
            _root_.Ring.choose k (i + q) * _root_.Ring.choose (m + q) j) := by rw [hs]; ring
      _ = (-1 : R) ^ (i + q) * _root_.Ring.choose k (i + q) *
            ((-1 : R) ^ i * ((i + q).choose i : R) * _root_.Ring.choose (m + q) j) := by
        rw [pow_add]; ring
  rw [Finset.sum_congr rfl hshift, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_smul, ← Finset.mul_sum, sum_antidiagonal_neg_one_pow_choose_mul_choose]

end TauCeti.Ring
