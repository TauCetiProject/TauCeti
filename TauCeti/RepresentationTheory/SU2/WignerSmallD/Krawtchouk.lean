/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Pochhammer
public import TauCeti.RepresentationTheory.SU2.WignerSmallD.Basic

/-!
# Krawtchouk polynomials and Wigner's small `d`-functions

The Krawtchouk polynomial `K_s(x; p, N) = F(-s, -x; -N; 1/p)` is the terminating sum
`Σ_{k ≤ s} (-s)_k (-x)_k / ((-N)_k k!) p^{-k}` (DLMF 18.20.6). For `s, x ≤ N` it is symmetric in
`s` and `x`, and `C(N, x) K_s(x)` is the coefficient of `t^x` in
`(1 + (1 - 1/p) t)^s (1 + t)^{N - s}`. Comparing with Edmonds's sum for `d^j_{m'm}(β)` in
ascending powers of `sin (β/2)` shows that the matrix elements of the middle Euler factor are
Krawtchouk polynomials of the column index with `p = sin² (β/2)`, and the orthogonality of the
columns of the unitary matrix `D^j(eulerMiddle β)` becomes the orthogonality of the Krawtchouk
polynomials for the binomial distribution.

## Main definitions

* `TauCeti.SU2.krawtchouk N s p x`: the Krawtchouk polynomial `K_s(x; p, N)`.

## Main results

* `TauCeti.SU2.krawtchouk_comm`: `K_s(x) = K_x(s)` for natural `s`, `x`.
* `TauCeti.SU2.choose_mul_krawtchouk`: for `s ≤ N`,
  `C(N, x) K_s(x) = Σ_{l + r = x} C(s, l) (1 - 1/p)^l C(N - s, r)`.
* `TauCeti.SU2.wignerSmallD_mul_cos_pow_eq_krawtchouk`: for `sin(β/2) ≠ 0`,
  `d_{ik}(β) c^d = (-1)^k √(C(d, i) C(d, k)) s^{i+k} c^{2d-i-k} K_i(k; s², d)`.
* `TauCeti.SU2.wignerSmallD_eq_krawtchouk`: for `0 < β < π` and `i, k ≤ d`,
  `d_{ik}(β) c^d = (-1)^k d! / √(i! k! (d-i)! (d-k)!) s^{i+k} c^{2d-i-k} K_i(k; s², d)` with
  `s = sin(β/2)`, `c = cos(β/2)`.
* `TauCeti.SU2.krawtchouk_orthogonal`: for `0 < p < 1` and `s, q ≤ N`,
  `Σ_x C(N, x) p^x (1 - p)^{N-x} K_s(x) K_q(x) = δ_{sq} ((1 - p)/p)^s / C(N, s)`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, Kluwer, 1991, §6.8.1, pp. 346–348.
* *NIST Digital Library of Mathematical Functions*, equation 18.20.6 and Table 18.19.1,
  <https://dlmf.nist.gov/18.20>.
-/

public section

open Finset Polynomial
open scoped Nat Real

namespace TauCeti.SU2

/-- The Krawtchouk polynomial `K_s(x; p, N) = Σ_{k ≤ s} (-s)_k (-x)_k / ((-N)_k k!) p^{-k}`
(DLMF 18.20.6), as a function of `x`. The theorems use it for `s ≤ N` and `p ≠ 0`. -/
noncomputable def krawtchouk (N s : ℕ) (p x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (s + 1),
    (ascPochhammer ℝ k).eval (-(s : ℝ)) * (ascPochhammer ℝ k).eval (-x) /
      ((ascPochhammer ℝ k).eval (-(N : ℝ)) * k.factorial) * (p⁻¹) ^ k

/-- The defining terminating sum of `krawtchouk`. -/
theorem krawtchouk_def (N s : ℕ) (p x : ℝ) :
    krawtchouk N s p x = ∑ k ∈ Finset.range (s + 1),
      (ascPochhammer ℝ k).eval (-(s : ℝ)) * (ascPochhammer ℝ k).eval (-x) /
        ((ascPochhammer ℝ k).eval (-(N : ℝ)) * k.factorial) * (p⁻¹) ^ k :=
  (rfl)

/-- `K_0(x) = 1`. -/
@[simp]
theorem krawtchouk_zero (N : ℕ) (p x : ℝ) : krawtchouk N 0 p x = 1 := by
  simp [krawtchouk_def]

/-- `K_1(x; p, N) = 1 - x / (N p)`, including the totalized cases `N = 0` and `p = 0`. -/
@[simp]
theorem krawtchouk_one (N : ℕ) (p x : ℝ) :
    krawtchouk N 1 p x = 1 - x / (N * p) := by
  simp [krawtchouk_def, sum_range_succ, div_mul_eq_div_mul_one_div]
  ring

/-- The normalization at zero is `K_s(0; p, N) = 1`. -/
@[simp]
theorem krawtchouk_natCast_zero (N s : ℕ) (p : ℝ) : krawtchouk N s p 0 = 1 := by
  rw [krawtchouk_def, sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- At a natural number `x`, the terms of the sum for `K_s(x)` with `k > x` vanish, so the sum may
be taken over any range containing `0, …, min s x`. -/
private theorem krawtchouk_eq_sum_range (N s x : ℕ) (p : ℝ) {m : ℕ} (hs : s ≤ m) :
    krawtchouk N s p x = ∑ k ∈ Finset.range (m + 1),
      (ascPochhammer ℝ k).eval (-(s : ℝ)) * (ascPochhammer ℝ k).eval (-(x : ℝ)) /
        ((ascPochhammer ℝ k).eval (-(N : ℝ)) * k.factorial) * (p⁻¹) ^ k := by
  rw [krawtchouk_def]
  refine sum_subset (range_subset_range.2 (by omega)) fun k _ hk ↦ ?_
  rw [mem_range, not_lt] at hk
  rw [ascPochhammer_eval_neg_natCast_of_lt (by omega), zero_mul, zero_div, zero_mul]

/-- **Symmetry.** For natural `s` and `x`, `K_s(x; p, N) = K_x(s; p, N)`. -/
theorem krawtchouk_comm (N s x : ℕ) (p : ℝ) : krawtchouk N s p x = krawtchouk N x p s := by
  rw [krawtchouk_eq_sum_range N s x p (le_max_left s x),
    krawtchouk_eq_sum_range N x s p (le_max_right s x)]
  refine sum_congr rfl fun k _ ↦ ?_
  ring

/-- **The Krawtchouk polynomial as a coefficient.** For `s ≤ N`, `C(N, x) K_s(x; p, N)` is the
coefficient of `t^x` in `(1 + (1 - 1/p) t)^s (1 + t)^{N - s}`:
`C(N, x) K_s(x) = Σ_{l + r = x} C(s, l) (1 - 1/p)^l C(N - s, r)`. -/
theorem choose_mul_krawtchouk (N s x : ℕ) (hs : s ≤ N) (p : ℝ) :
    (N.choose x : ℝ) * krawtchouk N s p x =
      ∑ lr ∈ antidiagonal x,
        (s.choose lr.1 : ℝ) * (1 - p⁻¹) ^ lr.1 * ((N - s).choose lr.2 : ℝ) := by
  have hcoeff : ((C (1 - p⁻¹) * X + 1) ^ s * (X + 1) ^ (N - s)).coeff x = ∑ lr ∈ antidiagonal x,
      (s.choose lr.1 : ℝ) * (1 - p⁻¹) ^ lr.1 * ((N - s).choose lr.2 : ℝ) := by
    rw [coeff_mul, show (C (1 - p⁻¹) * X + 1) ^ s = ((X + 1) ^ s).comp (C (1 - p⁻¹) * X) by
      simp only [pow_comp, add_comp, X_comp, one_comp]]
    refine sum_congr rfl fun lr _ ↦ ?_
    rw [comp_C_mul_X_coeff, coeff_X_add_one_pow, coeff_X_add_one_pow]
  rw [← hcoeff]
  -- Expand `(1 + (1 - u) t)^s = ((1 + t) - u t)^s` by the binomial theorem in `-u t`.
  have hQ : (C (1 - p⁻¹) * X + 1) ^ s * (X + 1) ^ (N - s) =
      ∑ j ∈ range (s + 1), C ((s.choose j : ℝ) * (-p⁻¹) ^ j) * (X ^ j * (X + 1) ^ (N - j)) := by
    rw [show C (1 - p⁻¹) * X + 1 = C (-p⁻¹) * X + (X + 1) by simp only [C_sub, C_1, C_neg]; ring,
      add_pow, sum_mul]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj : j ≤ s := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [show N - j = (s - j) + (N - s) by omega, pow_add, mul_pow, ← C_pow, C_mul, ← C_eq_natCast]
    ring
  rw [hQ, finsetSum_coeff, krawtchouk_def, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj : j ≤ s := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [coeff_C_mul, coeff_X_pow_mul', coeff_X_add_one_pow]
  split_ifs with hjx
  · have hN : (N.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
    have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
    have hmul : (N.choose x * x.choose j : ℝ) = N.choose j * (N - j).choose (x - j) := by
      exact_mod_cast Nat.choose_mul (n := N) (k := x) hjx
    rw [ascPochhammer_eval_neg_natCast, ascPochhammer_eval_neg_natCast,
      ascPochhammer_eval_neg_natCast]
    field_simp
    rw [neg_pow, one_pow, mul_one]
    linear_combination (-1 : ℝ) ^ j * (s.choose j : ℝ) * (1 / p) ^ j * hmul
  · rw [ascPochhammer_eval_neg_natCast_of_lt (n := j) (k := x) (by omega)]
    simp

/-- The coefficient sum of `TauCeti.SU2.choose_mul_krawtchouk` at row `k + n`, column `k` and
`N = k + e`, reindexed by `l = k - t` and extended to the range `t ≤ k + e`. -/
private theorem sum_antidiagonal_choose_mul_pow (k n e : ℕ) (a : ℝ) :
    ∑ lr ∈ antidiagonal (k + n), (k.choose lr.1 : ℝ) * a ^ lr.1 * (e.choose lr.2 : ℝ) =
      ∑ t ∈ range (k + e + 1), (k.choose t * e.choose (t + n) : ℕ) * a ^ (k - t) := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← sum_subset (range_subset_range.2 (by omega : k + 1 ≤ k + n + 1)) fun l _ hl ↦ by
      rw [mem_range, not_lt] at hl
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul],
    ← sum_subset (range_subset_range.2 (by omega : k + 1 ≤ k + e + 1)) fun t _ ht ↦ by
      rw [mem_range, not_lt] at ht
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul, Nat.cast_zero, zero_mul],
    ← sum_range_reflect]
  refine sum_congr rfl fun t ht ↦ ?_
  have ht : t ≤ k := Nat.lt_succ_iff.1 (mem_range.1 ht)
  rw [show k + 1 - 1 - t = k - t by omega, show k + n - (k - t) = t + n by omega,
    Nat.choose_symm ht]
  push_cast
  ring

/-- The case `k ≤ i` of `TauCeti.SU2.wignerSmallD_mul_cos_pow_eq_krawtchouk`. -/
private theorem wignerSmallD_mul_cos_pow_eq_krawtchouk_of_le {d i k : ℕ} (hki : k ≤ i)
    (hi : i ≤ d) {β : ℝ} (hs : Real.sin (β / 2) ≠ 0) :
    wignerSmallD d i k β * Real.cos (β / 2) ^ d =
      (-1) ^ k * √((d.choose i : ℝ) * d.choose k) * Real.sin (β / 2) ^ (i + k) *
        Real.cos (β / 2) ^ (2 * d - i - k) * krawtchouk d i (Real.sin (β / 2) ^ 2) k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hki
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (hki.trans hi)
  rw [wignerSmallD_add_add_eq_sum]
  set s := Real.sin (β / 2)
  set c := Real.cos (β / 2)
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hu : 1 - (s ^ 2)⁻¹ = -(c ^ 2 / s ^ 2) := by
    field_simp
    linarith
  have hC : ((k + e).choose (k + n) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hi).ne'
  have hK : krawtchouk (k + e) (k + n) (s ^ 2) k = ((k + e).choose (k + n) : ℝ)⁻¹ *
      ∑ t ∈ range (k + e + 1), (k.choose t * e.choose (t + n) : ℕ) * (1 - (s ^ 2)⁻¹) ^ (k - t) := by
    rw [krawtchouk_comm, eq_inv_mul_iff_mul_eq₀ hC, choose_mul_krawtchouk _ _ _ (by omega),
      Nat.add_sub_cancel_left, sum_antidiagonal_choose_mul_pow]
  -- `C(k + n, n) / C(e, n) = C(k + e, k) / C(k + e, k + n)`.
  have hratio : ((k + n).choose n : ℝ) / e.choose n =
      (k + e).choose (k + n) * (k + e).choose k / ((k + e).choose (k + n)) ^ 2 := by
    have he : (e.choose n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
    have hmul : ((k + e).choose (k + n) * (k + n).choose n : ℝ) =
        (k + e).choose k * e.choose n := by
      have h := Nat.choose_mul (n := k + e) (k := k + n) (s := k) (by omega)
      rw [Nat.choose_symm_add, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at h
      exact_mod_cast h
    rw [div_eq_div_iff he (pow_ne_zero 2 hC)]
    linear_combination ((k + e).choose (k + n) : ℝ) * hmul
  have hpre : √(((k + n).choose n : ℝ) / e.choose n) =
      √(((k + e).choose (k + n) : ℝ) * (k + e).choose k) * ((k + e).choose (k + n) : ℝ)⁻¹ := by
    rw [hratio, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _), div_eq_mul_inv]
  rw [hK, hpre,
    ← sum_subset (range_subset_range.2 (by omega : e - n + 1 ≤ k + e + 1)) fun t _ ht ↦ by
      rw [mem_range, not_lt] at ht
      rw [Nat.choose_eq_zero_of_lt (n := e) (by omega)]
      simp]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun t _ ↦ ?_
  by_cases htk : t ≤ k
  · by_cases hte : t + n ≤ e
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le htk
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hte
      rw [show t + a + (t + n + b) - n - 2 * t = a + b by omega, show t + a - t = a by omega,
        show 2 * (t + a + (t + n + b)) - (t + a + n) - (t + a) = 2 * t + n + 2 * b by omega, hu,
        neg_pow (c ^ 2 / s ^ 2), div_pow, ← pow_mul, ← pow_mul, pow_add (-1 : ℝ) t a]
      field_simp
      rw [← pow_mul (-1 : ℝ), pow_mul' (-1 : ℝ), neg_one_sq, one_pow]
      ring
    · rw [Nat.choose_eq_zero_of_lt (n := e) (by omega)]
      simp
  · rw [Nat.choose_eq_zero_of_lt (n := k) (by omega)]
    simp

/-- **Matrix elements as Krawtchouk polynomials of the column index.** For
`s = sin(β/2) ≠ 0`, with `c = cos(β/2)`:
`d_{ik}(β) c^d = (-1)^k √(C(d, i) C(d, k)) s^{i+k} c^{2d-i-k} K_i(k; s², d)`. If `i > d` or
`k > d`, both sides are `0`. -/
theorem wignerSmallD_mul_cos_pow_eq_krawtchouk (d i k : ℕ) {β : ℝ}
    (hs : Real.sin (β / 2) ≠ 0) :
    wignerSmallD d i k β * Real.cos (β / 2) ^ d =
      (-1) ^ k * √((d.choose i : ℝ) * d.choose k) * Real.sin (β / 2) ^ (i + k) *
        Real.cos (β / 2) ^ (2 * d - i - k) * krawtchouk d i (Real.sin (β / 2) ^ 2) k := by
  by_cases hi : i ≤ d
  swap
  · rw [wignerSmallD_eq_zero_of_lt_left (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp
  by_cases hk : k ≤ d
  swap
  · rw [wignerSmallD_eq_zero_of_lt_right (by omega), Nat.choose_eq_zero_of_lt (n := d) (k := k)
      (by omega)]
    simp
  rcases le_total k i with hki | hik
  · exact wignerSmallD_mul_cos_pow_eq_krawtchouk_of_le hki hi hs
  rw [wignerSmallD_swap, mul_assoc, wignerSmallD_mul_cos_pow_eq_krawtchouk_of_le hik hk hs,
    krawtchouk_comm d i, show 2 * d - k - i = 2 * d - i - k by omega, add_comm k i,
    mul_comm (d.choose k : ℝ), pow_add]
  have hsign : (-1 : ℝ) ^ i * (-1) ^ i = 1 := by rw [← mul_pow]; simp
  grind only

/-- **Matrix elements as Krawtchouk polynomials of the column index.** For `0 < β < π` and
`i, k ≤ d`, with `s = sin(β/2)`, `c = cos(β/2)`:
`d_{ik}(β) c^d = (-1)^k d! / √(i! k! (d-i)! (d-k)!) s^{i+k} c^{2d-i-k} K_i(k; s², d)`. -/
theorem wignerSmallD_eq_krawtchouk (d i k : ℕ) (hi : i ≤ d) (hk : k ≤ d) {β : ℝ}
    (hβ : β ∈ Set.Ioo 0 π) :
    wignerSmallD d i k β * Real.cos (β / 2) ^ d =
      (-1) ^ k * d.factorial /
          Real.sqrt (i.factorial * k.factorial * (d - i).factorial * (d - k).factorial) *
        Real.sin (β / 2) ^ (i + k) * Real.cos (β / 2) ^ (2 * d - i - k) *
        krawtchouk d i (Real.sin (β / 2) ^ 2) k := by
  have hs : 0 < Real.sin (β / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hβ.1])
    (by linarith [hβ.2, Real.pi_pos])
  rw [wignerSmallD_mul_cos_pow_eq_krawtchouk d i k hs.ne', mul_div_assoc]
  congr 4
  have hF : (0 : ℝ) < i ! * k ! * (d - i)! * (d - k)! := by positivity
  have h1 : ((d.choose i * i ! * (d - i)! : ℕ) : ℝ) = d ! := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have h2 : ((d.choose k * k ! * (d - k)! : ℕ) : ℝ) = d ! := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  push_cast at h1 h2
  rw [eq_div_iff (Real.sqrt_pos.2 hF).ne', ← Real.sqrt_mul (by positivity),
    show (d.choose i : ℝ) * d.choose k * (i ! * k ! * (d - i)! * (d - k)!) = (d ! : ℝ) ^ 2 by
      linear_combination ((d.choose k : ℝ) * k ! * (d - k)!) * h1 + (d ! : ℝ) * h2,
    Real.sqrt_sq (Nat.cast_nonneg _)]

/-- Convert a weighted Krawtchouk product into a product of small `d`-matrix entries. -/
private theorem krawtchouk_weight_mul_eq_wignerSmallD_mul (N s q x : ℕ)
    (hs : s ≤ N) (hq : q ≤ N) (hx : x ≤ N) {p β : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hsin : Real.sin (β / 2) = √p) (hcos : Real.cos (β / 2) = √(1 - p)) :
    (N.choose x : ℝ) * p ^ x * (1 - p) ^ (N - x) *
        krawtchouk N s p x * krawtchouk N q p x =
      ((-1) ^ (s + q) * √(1 - p) ^ (2 * N) /
        (√((N.choose s : ℝ) * N.choose q) * √p ^ (s + q) * √(1 - p) ^ (2 * N - s - q))) *
          (wignerSmallD N x s β * wignerSmallD N x q β) := by
  have hs0 : 0 < √p := Real.sqrt_pos.2 hp.1
  have hc0 : 0 < √(1 - p) := Real.sqrt_pos.2 (by linarith [hp.2])
  have h1p : 1 - p ≠ 0 := by linarith [hp.2]
  have hpow (y : ℝ) (hy : 0 ≤ y) (m : ℕ) : y ^ m = √y ^ (2 * m) := by
    rw [pow_mul, Real.sq_sqrt hy]
  have h₁ := wignerSmallD_mul_cos_pow_eq_krawtchouk N x s (hsin ▸ hs0.ne')
  have h₂ := wignerSmallD_mul_cos_pow_eq_krawtchouk N x q (hsin ▸ hs0.ne')
  rw [hsin, hcos, Real.sq_sqrt hp.1.le, krawtchouk_comm N x] at h₁ h₂
  rw [← eq_div_iff (pow_ne_zero _ hc0.ne')] at h₁ h₂
  have hCx := Real.mul_self_sqrt (Nat.cast_nonneg (N.choose x) : (0 : ℝ) ≤ N.choose x)
  simp only [h₁, h₂, Real.sqrt_mul (Nat.cast_nonneg _), Nat.sub_sub]
  rw [pow_sub₀ _ hc0.ne' (by omega : x + s ≤ 2 * N), pow_sub₀ _ hc0.ne' (by omega : x + q ≤ 2 * N),
    pow_sub₀ _ hc0.ne' (by omega : s + q ≤ 2 * N), pow_sub₀ _ h1p hx, hpow p hp.1.le,
    hpow (1 - p) (by linarith [hp.2]), hpow (1 - p) (by linarith [hp.2]) x]
  conv_lhs => rw [← hCx]
  have hCs : √(N.choose s : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 (Nat.choose_pos hs))
  have hCq : √(N.choose q : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 (Nat.choose_pos hq))
  rw [pow_add (-1 : ℝ) s q]
  field_simp
  rw [← pow_mul (-1 : ℝ), pow_mul' (-1 : ℝ), neg_one_sq, one_pow,
    ← pow_mul (-1 : ℝ), pow_mul' (-1 : ℝ), neg_one_sq, one_pow]
  ring

/-- **Krawtchouk orthogonality, from unitarity.** For `0 < p < 1` and `s, q ≤ N`,
`Σ_x C(N, x) p^x (1 - p)^{N-x} K_s(x) K_q(x) = δ_{sq} ((1 - p)/p)^s / C(N, s)`: the columns of the
orthogonal matrix `d^{N/2}(β)` with `sin² (β/2) = p` are orthonormal. -/
theorem krawtchouk_orthogonal (N s q : ℕ) (hs : s ≤ N) (hq : q ≤ N) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) :
    ∑ x ∈ Finset.range (N + 1), (N.choose x : ℝ) * p ^ x * (1 - p) ^ (N - x) *
        krawtchouk N s p x * krawtchouk N q p x =
      if s = q then ((1 - p) / p) ^ s / N.choose s else 0 := by
  -- The angle `β = 2 arcsin √p` has `sin (β/2) = √p` and `cos (β/2) = √(1 - p)`.
  set β := 2 * Real.arcsin √p
  have hsin : Real.sin (β / 2) = √p := by
    rw [show β / 2 = Real.arcsin √p by ring, Real.sin_arcsin (by linarith [Real.sqrt_nonneg p])
      (Real.sqrt_le_one.2 hp.2.le)]
  have hcos : Real.cos (β / 2) = √(1 - p) := by
    rw [show β / 2 = Real.arcsin √p by ring, Real.cos_arcsin, Real.sq_sqrt hp.1.le]
  have hc0 : 0 < √(1 - p) := Real.sqrt_pos.2 (by linarith [hp.2])
  have hpow (y : ℝ) (hy : 0 ≤ y) (m : ℕ) : y ^ m = √y ^ (2 * m) := by
    rw [pow_mul, Real.sq_sqrt hy]
  set R : ℝ := (-1) ^ (s + q) * √(1 - p) ^ (2 * N) /
    (√((N.choose s : ℝ) * N.choose q) * √p ^ (s + q) * √(1 - p) ^ (2 * N - s - q))
  have hterm : ∀ x ∈ range (N + 1), (N.choose x : ℝ) * p ^ x * (1 - p) ^ (N - x) *
      krawtchouk N s p x * krawtchouk N q p x =
        R * (wignerSmallD N x s β * wignerSmallD N x q β) := fun x hx ↦
    krawtchouk_weight_mul_eq_wignerSmallD_mul N s q x hs hq
      (Nat.lt_succ_iff.1 (mem_range.1 hx)) hp hsin hcos
  rw [sum_congr rfl hterm, ← mul_sum, sum_wignerSmallD_mul_wignerSmallD N s q hs hq]
  split_ifs with hsq
  · subst hsq
    have hC : (N.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hs).ne'
    simp only [R, mul_one]
    rw [Real.sqrt_mul_self (Nat.cast_nonneg _), Nat.sub_sub,
      pow_sub₀ _ hc0.ne' (by omega : s + s ≤ 2 * N), ← two_mul, pow_mul, neg_one_sq, one_pow,
      div_pow, hpow p hp.1.le, hpow (1 - p) (by linarith [hp.2])]
    field_simp
  · rw [mul_zero]

end TauCeti.SU2
