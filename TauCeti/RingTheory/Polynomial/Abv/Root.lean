/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Absolute values of roots of monic polynomials

Let `v` be a real absolute value on a ring `R`, and `b` a root of a monic polynomial `P` whose
coefficients are mapped to `R`. If a real number `B ≥ 1` bounds the sum of the absolute values of
the lower coefficients of `P`, then `v b ≤ B`. If `v` is nonarchimedean, it suffices that `B` bounds
each of the lower coefficients.

Mathlib's `Polynomial.IsRoot.norm_lt_cauchyBound` is a bound of the first kind for normed division
rings, and Mathlib's `norm_root_le_spectralValue` one of the second kind for algebra norms over a
nonarchimedean normed field. Here `v` ranges over all absolute values of one ring, as in
estimates of heights.

## Main results

* `AbsoluteValue.apply_le_of_monic_of_eval₂_eq_zero`: the bound for every absolute value.
* `IsNonarchimedean.apply_le_of_monic_of_eval₂_eq_zero`: the bound for a nonarchimedean one.
-/

public section

open Polynomial Finset

variable {A R : Type*} [CommRing A] [CommRing R] {φ : A →+* R} {P : A[X]} {b : R}

/-- A root of a monic polynomial, raised to the degree, is minus the value of the lower terms. -/
private theorem pow_natDegree_eq_neg_sum (hP : P.Monic) (hb : P.eval₂ φ b = 0) :
    b ^ P.natDegree = -∑ k ∈ range P.natDegree, φ (P.coeff k) * b ^ k := by
  rw [eval₂_eq_sum_range, sum_range_succ, hP.coeff_natDegree, map_one, one_mul] at hb
  exact eq_neg_of_add_eq_zero_right hb

/-- If the powers of `b` below the degree contribute at most `B * v b ^ (n - 1)`, then
`v b ≤ B`. -/
private theorem AbsoluteValue.le_of_pow_le (v : AbsoluteValue R ℝ) {B : ℝ} {n : ℕ} (hB : 1 ≤ B)
    (h : 1 ≤ v b → v b ^ n ≤ B * v b ^ (n - 1)) (hn : n ≠ 0) : v b ≤ B := by
  rcases le_total (v b) 1 with h1 | h1
  · exact h1.trans hB
  · have h := h h1
    rw [← mul_pow_sub_one hn] at h
    exact le_of_mul_le_mul_right h (pow_pos (zero_lt_one.trans_le h1) _)

/-- **A bound for the roots of a monic polynomial.** Let `b` be a root of a monic polynomial `P`,
with coefficients mapped to `R` by `φ`. If `B ≥ 1` is at least the sum of the absolute values of the
coefficients of `P` below the leading one, then `v b ≤ B`. -/
theorem AbsoluteValue.apply_le_of_monic_of_eval₂_eq_zero (v : AbsoluteValue R ℝ) (hP : P.Monic)
    (hb : P.eval₂ φ b = 0) {B : ℝ} (hB : 1 ≤ B)
    (h : ∑ k ∈ range P.natDegree, v (φ (P.coeff k)) ≤ B) : v b ≤ B := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim b 0, map_zero]
    exact zero_le_one.trans hB
  have hpow := pow_natDegree_eq_neg_sum hP hb
  have hn : P.natDegree ≠ 0 := fun h0 ↦ by simp [h0] at hpow
  refine v.le_of_pow_le hB (fun h1 ↦ ?_) hn
  rw [← v.map_pow, hpow, v.map_neg]
  calc v (∑ k ∈ range P.natDegree, φ (P.coeff k) * b ^ k)
      ≤ ∑ k ∈ range P.natDegree, v (φ (P.coeff k)) * v b ^ (P.natDegree - 1) := by
        refine (v.sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
        rw [v.map_mul, v.map_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ h1 (Nat.le_sub_one_of_lt (mem_range.mp hk))) (v.nonneg _)
    _ ≤ B * v b ^ (P.natDegree - 1) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right h (pow_nonneg (v.nonneg _) _)

/-- **A nonarchimedean bound for the roots of a monic polynomial.** Let `b` be a root of a monic
polynomial `P`, with coefficients mapped to `R` by `φ`, and let `v` be nonarchimedean. If `B ≥ 1` is
at least the absolute value of each coefficient of `P` below the leading one, then `v b ≤ B`. -/
theorem IsNonarchimedean.apply_le_of_monic_of_eval₂_eq_zero {v : AbsoluteValue R ℝ}
    (hv : IsNonarchimedean v) (hP : P.Monic) (hb : P.eval₂ φ b = 0) {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ k < P.natDegree, v (φ (P.coeff k)) ≤ B) : v b ≤ B := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim b 0, map_zero]
    exact zero_le_one.trans hB
  have hpow := pow_natDegree_eq_neg_sum hP hb
  have hn : P.natDegree ≠ 0 := fun h0 ↦ by simp [h0] at hpow
  refine v.le_of_pow_le hB (fun h1 ↦ ?_) hn
  obtain ⟨k, hk, hle⟩ := hv.finset_image_add_of_nonempty (fun k ↦ φ (P.coeff k) * b ^ k)
    (nonempty_range_iff.mpr hn)
  rw [← v.map_pow, hpow, v.map_neg]
  refine hle.trans ?_
  rw [v.map_mul, v.map_pow]
  exact mul_le_mul (h k (mem_range.mp hk))
    (pow_le_pow_right₀ h1 (Nat.le_sub_one_of_lt (mem_range.mp hk))) (pow_nonneg (v.nonneg _) _)
    (zero_le_one.trans hB)
