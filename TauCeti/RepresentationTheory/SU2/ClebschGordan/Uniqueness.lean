/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.ClebschGordan.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.RepresentationTheory.SU2.ClebschGordan.Ladder
import TauCeti.RepresentationTheory.SU2.ClebschGordan.Orthogonality
import TauCeti.RepresentationTheory.SU2.ClebschGordan.Recursion
import TauCeti.RepresentationTheory.SU2.ClebschGordan.SpecialValues

/-!
# Uniqueness of the Clebsch–Gordan coefficients by lowering

For fixed spins `a / 2` and `b / 2`, the lowering recursion determines each coupled multiplet
from its top vector (`TauCeti.SU2.eq_clebschGordan_of_lowering_of_top`). Even the top vectors
are determined if the coefficients are orthonormal and satisfy the Condon–Shortley phase
convention (`TauCeti.SU2.eq_clebschGordan_of_lowering`).

In fact only the two endpoint norms and some orthogonality between different spins are needed.
Work downwards in the doubled spin `d`. Pair the bottom vector with a coupled vector of spin
`e / 2` and index `k`. Moving all `d` lowering steps to the other side raises `k` to `k + d`,
so the pairing vanishes for `k + d > e`. For larger spins the remaining pairings vanish by
orthogonality and induction. Thus the bottom vector is a multiple of the canonical one.
The same multiplier occurs at the top, where normalization and phase fix it to be one.
This argument uses neither a weight restriction on the candidate nor a raising recursion for it.

## References

* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957,
  (3.5.4), (3.5.9) and (3.5.11), pp. 38–40.
-/

public section

namespace TauCeti.SU2

open Finset

variable {a b d : ℕ}

/-- Pair the candidate column of index `i` with the canonical column of labels `(e, k)`. -/
private noncomputable def overlap (a b : ℕ) (F : ℕ → ℕ → ℕ → ℝ) (i e k : ℕ) : ℝ :=
  ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1), clebschGordan a b e p q k * F p q i

section Multiplet

variable {F : ℕ → ℕ → ℕ → ℝ}
  (hlower : ∀ i, i < d → ∀ p, p ≤ a → ∀ q, q ≤ b →
    Real.sqrt (((i + 1) * (d - i) : ℕ) : ℝ) * F p q i =
      Real.sqrt (((p + 1) * (a - p) : ℕ) : ℝ) * F (p + 1) q (i + 1) +
      Real.sqrt (((q + 1) * (b - q) : ℕ) : ℝ) * F p (q + 1) (i + 1))

include hlower

/-- The lowering recursion with prescribed top coefficients determines all coefficients in one
multiplet. This holds even for an inadmissible spin, whose prescribed top is zero. -/
theorem eq_clebschGordan_of_lowering_of_top
    (htop : ∀ p, p ≤ a → ∀ q, q ≤ b → F p q d = clebschGordan a b d p q d)
    {i p q : ℕ} (hi : i ≤ d) (hp : p ≤ a) (hq : q ≤ b) :
    F p q i = clebschGordan a b d p q i := by
  induction hi using Nat.decreasingInduction generalizing p q with
  | self => exact htop p hp q hq
  | of_succ i hi ih =>
    apply mul_left_cancel₀ (sqrt_succ_mul_sub_pos hi).ne'
    rw [hlower i hi p hp q hq, clebschGordan_lowering]
    congr 1
    · rcases hp.eq_or_lt with rfl | h
      · simp
      · rw [ih h hq]
    · rcases hq.eq_or_lt with rfl | h
      · simp
      · rw [ih hp h]

/-- One lowering step on the candidate transfers to one raising step on the coupled vector. -/
private theorem overlap_step {i : ℕ} (hi : i < d) (e k : ℕ) :
    Real.sqrt (((i + 1) * (d - i) : ℕ) : ℝ) * overlap a b F i e k =
      Real.sqrt (((k + 1) * (e - k) : ℕ) : ℝ) * overlap a b F (i + 1) e (k + 1) := by
  -- The third spin is zero, so its ladder term vanishes.
  have h := sum_mul_lowering_eq_sum_raising_mul a b 0
    (fun p q _ ↦ clebschGordan a b e p q k) (fun p q _ ↦ F p q (i + 1))
  simp only [zero_add, sum_range_one, Nat.sub_self, mul_zero, zero_mul, Nat.cast_zero,
    Real.sqrt_zero, add_zero, ← clebschGordan_raising_truncated] at h
  unfold overlap
  simp only [mul_sum, ← mul_assoc] at h ⊢
  rw [← h]
  refine sum_congr rfl fun p hp ↦ sum_congr rfl fun q hq ↦ ?_
  rw [mul_assoc, mul_left_comm, hlower i hi p (by simpa using hp) q (by simpa using hq)]

/-- A column too close to the top cannot survive all the transferred raising steps. -/
private theorem overlap_eq_zero {i : ℕ} (hi : i ≤ d) {e k : ℕ} (h : e + i < k + d) :
    overlap a b F i e k = 0 := by
  induction hi using Nat.decreasingInduction generalizing k with
  | self => simp [overlap, clebschGordan_eq_zero_of_lt (show e < k by omega)]
  | of_succ i hi ih =>
    apply mul_left_cancel₀ (sqrt_succ_mul_sub_pos hi).ne'
    rw [overlap_step hlower hi, ih (k := k + 1) (by omega), mul_zero, mul_zero]

/-- The diagonal overlap is constant along the multiplet. -/
private theorem overlap_eq_top {i : ℕ} (hi : i ≤ d) :
    overlap a b F i d i = overlap a b F d d d := by
  induction hi using Nat.decreasingInduction with
  | self => rfl
  | of_succ i hi ih =>
    exact (mul_left_cancel₀ (sqrt_succ_mul_sub_pos hi).ne' (overlap_step hlower hi d i)).trans ih

/-- At the bottom, only the canonical bottom vector remains once the larger spins have
been excluded. -/
private theorem bottom_eq_mul (hd : IsTriad a b d)
    (horth : ∀ e, IsTriad a b e → d < e → ∀ k, k + d ≤ e → overlap a b F 0 e k = 0)
    {p q : ℕ} (hp : p ≤ a) (hq : q ≤ b) :
    F p q 0 = clebschGordan a b d p q 0 * overlap a b F 0 d 0 := by
  have hsum : F p q 0 = ∑ e ∈ range (a + b + 1), ∑ k ∈ range (e + 1),
      clebschGordan a b e p q k * overlap a b F 0 e k := by
    -- Expand the bottom vector by completeness in the product indices.
    rw [sum_sigma']
    simp only [overlap, mul_sum, ← mul_assoc]
    rw [← sum_comm_cycle]
    simp only [← sum_mul, sum_sigma, sum_clebschGordan_mul_clebschGordan_right hp hq,
      ite_and, ite_mul, one_mul, zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq,
      mem_range, Nat.lt_succ_iff, hp, hq, ite_true]
  rw [hsum, sum_eq_single_of_mem d (mem_range.2 (Nat.lt_succ_of_le hd.le_add))]
  · refine sum_eq_single_of_mem 0 (by simp) fun k _ hk ↦ ?_
    rw [overlap_eq_zero hlower (Nat.zero_le d) (by omega), mul_zero]
  · refine fun e _ hne ↦ sum_eq_zero fun k _ ↦ ?_
    by_cases he : IsTriad a b e
    · by_cases hk : k + d ≤ e
      · rw [horth e he (by omega) k hk, mul_zero]
      · rw [overlap_eq_zero hlower (Nat.zero_le d) (by omega), mul_zero]
    · rw [clebschGordan_eq_zero_of_not_isTriad he, zero_mul]

/-- Normalization at the bottom fixes the absolute value of the top overlap. -/
private theorem overlap_top_mul_self (hd : IsTriad a b d)
    (horth : ∀ e, IsTriad a b e → d < e → ∀ k, k + d ≤ e → overlap a b F 0 e k = 0)
    (hbottom : ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1), F p q 0 * F p q 0 = 1) :
    overlap a b F d d d * overlap a b F d d d = 1 := by
  rw [← overlap_eq_top hlower (Nat.zero_le d), ← hbottom]
  conv_lhs => lhs; unfold overlap
  simp only [sum_mul]
  refine sum_congr rfl fun p hp ↦ sum_congr rfl fun q hq ↦ ?_
  rw [mul_right_comm, ← bottom_eq_mul hlower hd horth (by simpa using hp) (by simpa using hq)]

end Multiplet

/-- The squared distance to the projection onto the top column vanishes when both have
unit norm. The phase then selects the positive sign. -/
private theorem top_eq_of_overlap {F : ℕ → ℕ → ℕ → ℝ} (hd : IsTriad a b d)
    (htop : ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1), F p q d * F p q d = 1)
    (hphase : 0 ≤ F a ((d + b - a) / 2) d)
    (ht : overlap a b F d d d * overlap a b F d d d = 1) :
    ∀ p, p ≤ a → ∀ q, q ≤ b → F p q d = clebschGordan a b d p q d := by
  let t := overlap a b F d d d
  have hc : ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1),
      clebschGordan a b d p q d * clebschGordan a b d p q d = 1 := by
    rw [sum_clebschGordan_mul_clebschGordan hd le_rfl]
    simp
  have hdist : ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1),
      (F p q d - t * clebschGordan a b d p q d) ^ 2 = 0 := by
    calc
      _ = (∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1), F p q d * F p q d) -
          2 * t * overlap a b F d d d + t * t *
          ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1),
            clebschGordan a b d p q d * clebschGordan a b d p q d := by
        simp only [overlap, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by
        rw [htop, hc, mul_assoc 2]
        norm_num [t, ht]
  have heq (p : ℕ) (hp : p ≤ a) (q : ℕ) (hq : q ≤ b) :
      F p q d = t * clebschGordan a b d p q d := by
    have hrow := (sum_eq_zero_iff_of_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _).1
      hdist p (mem_range.2 (Nat.lt_succ_of_le hp))
    exact sub_eq_zero.1 ((sum_sq_eq_zero_iff _ _).1 hrow q (mem_range.2 (Nat.lt_succ_of_le hq)))
  rcases mul_self_eq_one_iff.1 ht with h | h
  · simpa only [t, h, one_mul] using heq
  · have hq : (d + b - a) / 2 ≤ b := by have := hd.le_add; omega
    rw [heq a le_rfl _ hq, show t = -1 from h, neg_one_mul] at hphase
    exact absurd hphase (not_le.2 (neg_neg_of_pos (clebschGordan_pos hd)))

/-- **Uniqueness by recursion**. A real array satisfying the lowering recursion for each
admissible spin, orthonormality and the Condon–Shortley convention agrees with the
Clebsch–Gordan coefficients on every admissible multiplet. It suffices to normalize the top
and bottom columns, require the distinguished top entry to be nonnegative, and make the bottom
column orthogonal to columns of larger spin with at least `d` raising steps available. -/
theorem eq_clebschGordan_of_lowering {F : ℕ → ℕ → ℕ → ℕ → ℝ}
    (hlower : ∀ d, IsTriad a b d → ∀ i, i < d → ∀ p, p ≤ a → ∀ q, q ≤ b →
      Real.sqrt (((i + 1) * (d - i) : ℕ) : ℝ) * F d p q i =
        Real.sqrt (((p + 1) * (a - p) : ℕ) : ℝ) * F d (p + 1) q (i + 1) +
        Real.sqrt (((q + 1) * (b - q) : ℕ) : ℝ) * F d p (q + 1) (i + 1))
    (hunit : ∀ d, IsTriad a b d → ∀ i, i = 0 ∨ i = d →
      ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1), F d p q i * F d p q i = 1)
    (horth : ∀ d, IsTriad a b d → ∀ e, IsTriad a b e → d < e → ∀ k, k + d ≤ e →
      ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1), F e p q k * F d p q 0 = 0)
    (hphase : ∀ d, IsTriad a b d → 0 ≤ F d a ((d + b - a) / 2) d)
    (hd : IsTriad a b d) {i p q : ℕ} (hi : i ≤ d) (hp : p ≤ a) (hq : q ≤ b) :
    F d p q i = clebschGordan a b d p q i := by
  induction hn : a + b - d using Nat.strong_induction_on generalizing d i p q with
  | ind n ih =>
    have hlarge (e : ℕ) (he : IsTriad a b e) (hde : d < e) (k : ℕ) (hk : k + d ≤ e) :
        overlap a b (F d) 0 e k = 0 := by
      rw [← horth d hd e he hde k hk]
      have hlt : a + b - e < n := by have := he.le_add; omega
      unfold overlap
      refine sum_congr rfl fun r hr ↦ sum_congr rfl fun s hs ↦ ?_
      rw [ih _ hlt he (show k ≤ e by omega) (by simpa using hr) (by simpa using hs) rfl]
    have ht := overlap_top_mul_self (hlower d hd) hd hlarge (hunit d hd 0 (.inl rfl))
    exact eq_clebschGordan_of_lowering_of_top (hlower d hd)
      (top_eq_of_overlap hd (hunit d hd d (.inr rfl)) (hphase d hd) ht) hi hp hq

end TauCeti.SU2
