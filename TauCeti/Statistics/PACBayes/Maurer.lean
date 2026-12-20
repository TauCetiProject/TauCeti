/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Envelope
import TauCeti.Analysis.SpecialFunctions.Integrals.Sqrt.Quadratic

/-!
# Maurer's combinatorial sum bound

Maurer's exponential moment inequality for the binary relative entropy reduces, for an i.i.d.
Bernoulli sample of size `n`, to the distribution-free sum

`ξ(n) = ∑_{k=0}^n C(n, k) (k / n)^k (1 - k / n)^(n - k)`.

This file proves Maurer's bound `ξ(n) ≤ 2 √n` for every `n ≠ 0`, with equality at `n = 1`. For
`1 ≤ n ≤ 7` it follows from the exact rational values. For `n ≥ 8` the two endpoint terms are `1`,
and each interior term is at most `exp (1 / (12 n)) √(n / (2 π)) / √(k (n - k))` by Robbins's upper
Stirling bound (`Stirling.factorial_le_stirling`) for `n!` and Mathlib's lower
Stirling bound `Stirling.le_factorial_stirling` for `k!` and `(n - k)!`. The Riemann-sum comparison
`∑_{k=1}^{n-1} 1 / √(k (n - k)) ≤ π` (`TauCeti.sum_Ico_one_div_sqrt_mul_sub_le_pi`) then gives
`ξ(n) ≤ exp (1 / (12 n)) √(π n / 2) + 2 ≤ 2 √n`.

## Main results

* `TauCeti.PACBayes.choose_mul_pow_le_stirling`: the Stirling estimate for one interior term.
* `TauCeti.PACBayes.sum_choose_mul_pow_le_two_mul_sqrt`: Maurer's combinatorial bound
  `∑_{k=0}^n C(n, k) (k / n)^k (1 - k / n)^(n - k) ≤ 2 √n` for `n ≠ 0`.

## References

* A. Maurer, *A note on the PAC Bayesian theorem*, arXiv:cs/0411099 (2004), Theorem 1 and the
  remark after it (p. 3), and the proof of Theorem 1 (pp. 5–6).
* H. Robbins, *A remark on Stirling's formula*, Amer. Math. Monthly 62 (1955), 26–29.
-/

public section

open Real Nat

namespace TauCeti.PACBayes

/-- Stirling estimate for an interior term of Maurer's sum: for `0 < k < n`,
`C(n, k) (k / n)^k (1 - k / n)^(n - k) ≤ exp (1 / (12 n)) √(n / (2 π)) (1 / √(k (n - k)))`. -/
theorem choose_mul_pow_le_stirling {n k : ℕ} (hk : k ≠ 0) (hkn : k < n) :
    (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) ≤
      exp (1 / (12 * n)) * √(n / (2 * π)) * (1 / √((k : ℝ) * (n - k))) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hkn.le
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 (by omega)
  have hsub : 1 - (k : ℝ) / (k + l) = l / (k + l) := by
    rw [one_sub_div (by positivity), add_sub_cancel_left]
  rw [Nat.cast_choose ℝ (Nat.le_add_right k l), Nat.add_sub_cancel_left]
  push_cast
  rw [hsub, add_sub_cancel_left]
  -- Robbins's bound in the numerator, Mathlib's lower Stirling bound in the denominator.
  have hfrac : ((k + l) ! : ℝ) / (k ! * l !) ≤
      √(2 * π * (k + l)) * ((k + l) / exp 1) ^ (k + l) * exp (1 / (12 * (k + l))) /
        ((√(2 * π * k) * (k / exp 1) ^ k) * (√(2 * π * l) * (l / exp 1) ^ l)) := by
    refine div_le_div₀ (by positivity) ?_ (by positivity) (mul_le_mul
      (Stirling.le_factorial_stirling k) (Stirling.le_factorial_stirling l) (by positivity)
      (by positivity))
    exact_mod_cast Stirling.factorial_le_stirling (n := k + l) (by omega)
  calc _ = ((k + l) ! : ℝ) / (k ! * l !) * ((k / (k + l)) ^ k * (l / (k + l)) ^ l) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hfrac (by positivity)
    _ = _ := by
      -- Split every power of a quotient so that `field_simp` can cancel `(k + l) ^ k` and `e ^ k`.
      simp only [div_pow, pow_add]
      rw [sqrt_mul (by positivity) (k + l : ℝ), sqrt_mul (by positivity) (k : ℝ),
        sqrt_mul (by positivity) (l : ℝ), sqrt_div (by positivity), sqrt_mul hk0.le]
      field_simp

/-- **Maurer's combinatorial sum bound.** For every `n ≠ 0`,
`∑_{k=0}^n C(n, k) (k / n)^k (1 - k / n)^(n - k) ≤ 2 √n`, with equality at `n = 1`. -/
theorem sum_choose_mul_pow_le_two_mul_sqrt {n : ℕ} (hn : n ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) ≤ 2 * √n := by
  by_cases hn8 : 8 ≤ n
  swap
  · -- For `1 ≤ n ≤ 7`, compare squares and evaluate both sides exactly.
    refine (sq_le_sq₀ (Finset.sum_nonneg fun k hk ↦ ?_) (by positivity)).1 ?_
    · have h1 : 0 ≤ 1 - (k : ℝ) / n := sub_nonneg.2 (div_le_one_of_le₀
        (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) (Nat.cast_nonneg n))
      positivity
    · rw [mul_pow, sq_sqrt (Nat.cast_nonneg n)]
      obtain ⟨hpos, hlt⟩ : 1 ≤ n ∧ n ≤ 7 := ⟨Nat.pos_of_ne_zero hn, by omega⟩
      interval_cases n <;> norm_num [Finset.sum_range_succ, Nat.choose]
  have hnR : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  -- The endpoint terms `k = 0` and `k = n` are both `1`.
  rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ (by omega : 0 < n),
    div_self (by positivity : (n : ℝ) ≠ 0)]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.cast_zero, zero_div,
    pow_zero, one_pow, sub_zero, sub_self, Nat.sub_self, mul_one, Nat.sub_zero]
  have hsum : ∑ k ∈ Finset.Ico 1 n,
      (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) ≤
      exp (1 / (12 * n)) * √(n / (2 * π)) * π := by
    calc _ ≤ ∑ k ∈ Finset.Ico 1 n,
            exp (1 / (12 * n)) * √(n / (2 * π)) * (1 / √((k : ℝ) * (n - k))) :=
          Finset.sum_le_sum fun k hk ↦
            choose_mul_pow_le_stirling (Nat.one_le_iff_ne_zero.1 (Finset.mem_Ico.1 hk).1)
              (Finset.mem_Ico.1 hk).2
      _ ≤ exp (1 / (12 * n)) * √(n / (2 * π)) * π := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_Ico_one_div_sqrt_mul_sub_le_pi n) (by positivity)
  have hpi : √((n : ℝ) / (2 * π)) * π = √(π / 2) * √n := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity), sq_sqrt (by positivity)]
    field_simp
  -- Numerical constants: `exp (1 / (12 n)) ≤ 96 / 95`, `√(π / 2) ≤ 1.255` and `√n ≥ 2.8`.
  have h96 : 1 / (12 * (n : ℝ)) ≤ 1 / 96 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hexp : exp (1 / (12 * n)) ≤ 96 / 95 := (exp_le_exp.2 h96).trans
    ((exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_eq (by norm_num))
  have hpi2 : √(π / 2) ≤ 1.255 :=
    (sqrt_le_left (by norm_num)).2 (by norm_num; linarith [pi_lt_d2])
  have hsqrt : (2.8 : ℝ) ≤ √n := (le_sqrt (by norm_num) (by linarith)).2 (by norm_num; linarith)
  have hprod := mul_le_mul_of_nonneg_right
    ((mul_le_mul hexp hpi2 (sqrt_nonneg _) (by norm_num)).trans (by norm_num : (96 / 95 : ℝ) *
      1.255 ≤ 1.27)) (sqrt_nonneg (n : ℝ))
  have hcomb : exp (1 / (12 * n)) * √(n / (2 * π)) * π =
      exp (1 / (12 * n)) * √(π / 2) * √n := by
    rw [mul_assoc, hpi, ← mul_assoc]
  linarith

end TauCeti.PACBayes
