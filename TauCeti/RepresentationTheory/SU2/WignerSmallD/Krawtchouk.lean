/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Krawtchouk
public import TauCeti.RepresentationTheory.SU2.WignerSmallD.Basic
import TauCeti.Algebra.Ring.Parity
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Data.Nat.Choose.Sum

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

The polynomial and its elementary identities are defined in
`TauCeti.Analysis.SpecialFunctions.Krawtchouk`.

## Main results

* `TauCeti.SU2.wignerSmallD_mul_cos_pow_eq_krawtchoukPolynomial`: for `sin(β/2) ≠ 0`,
  `d_{ik}(β) c^d = (-1)^k √(C(d, i) C(d, k)) s^{i+k} c^{2d-i-k} K_i(k; s², d)`.
* `TauCeti.SU2.wignerSmallD_eq_krawtchouk`: for `sin(β/2) ≠ 0` (e.g. `0 < β < π`) and
  `i, k ≤ d`,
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

/-- The prefactor of Edmonds's sum for `d^j_{m'm}(β)` in terms of `√(C(d, i) C(d, k))`, for
`d = k + e` and `i = k + n`. -/
private theorem sqrt_choose_div_choose (k n e : ℕ) :
    √(((k + n).choose n : ℝ) / e.choose n) =
      √(((k + e).choose (k + n) : ℝ) * (k + e).choose k) * ((k + e).choose (k + n) : ℝ)⁻¹ := by
  rcases lt_or_ge e n with hen | hen
  · simp [Nat.choose_eq_zero_of_lt hen, Nat.choose_eq_zero_of_lt (Nat.add_lt_add_left hen k)]
  have hC : ((k + e).choose (k + n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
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
  rw [hratio, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _), div_eq_mul_inv]

/-- The case `k ≤ i` of `TauCeti.SU2.wignerSmallD_mul_cos_pow_eq_krawtchoukPolynomial`. -/
private theorem wignerSmallD_mul_cos_pow_eq_krawtchoukPolynomial_of_le {d i k : ℕ} (hki : k ≤ i)
    (hi : i ≤ d) {β : ℝ} (hs : Real.sin (β / 2) ≠ 0) :
    wignerSmallD d i k β * Real.cos (β / 2) ^ d =
      (-1) ^ k * √((d.choose i : ℝ) * d.choose k) * Real.sin (β / 2) ^ (i + k) *
        Real.cos (β / 2) ^ (2 * d - i - k) * krawtchoukPolynomial d i (Real.sin (β / 2) ^ 2) k := by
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
  have hK : krawtchoukPolynomial (k + e) (k + n) (s ^ 2) k = ((k + e).choose (k + n) : ℝ)⁻¹ *
      ∑ t ∈ range (k + e + 1), (k.choose t * e.choose (t + n) : ℕ) * (1 - (s ^ 2)⁻¹) ^ (k - t) := by
    rw [krawtchoukPolynomial_comm, eq_inv_mul_iff_mul_eq₀ hC,
      choose_mul_krawtchoukPolynomial _ _ _ (by omega),
      Nat.add_sub_cancel_left, sum_antidiagonal_choose_mul_pow]
  rw [hK, sqrt_choose_div_choose,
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
      -- With `(-1)^(t + a) = (-1)^t ((-1)^a)⁻¹`, `field_simp` cancels the `(-1)^a` of `hu`.
      -- The two exponents of `c`, without truncated subtraction so that `field_simp` applies.
      have hexp : t + a + (t + n + b) - n - 2 * t = a + b := by omega
      have hexp' : 2 * (t + a + (t + n + b)) - (t + a + n) - (t + a) = 2 * t + n + 2 * b := by
        omega
      rw [hexp, Nat.add_sub_cancel_left, hexp', hu,
        pow_add (-1 : ℝ) t a, ← inv_neg_one_pow a, neg_pow (c ^ 2 / s ^ 2), div_pow,
        ← pow_mul, ← pow_mul]
      field_simp; ring
    · rw [Nat.choose_eq_zero_of_lt (n := e) (by omega)]
      simp
  · rw [Nat.choose_eq_zero_of_lt (n := k) (by omega)]
    simp

/-- **Matrix elements as Krawtchouk polynomials of the column index.** For
`s = sin(β/2) ≠ 0`, with `c = cos(β/2)`:
`d_{ik}(β) c^d = (-1)^k √(C(d, i) C(d, k)) s^{i+k} c^{2d-i-k} K_i(k; s², d)`. If `i > d` or
`k > d`, both sides are `0`. -/
theorem wignerSmallD_mul_cos_pow_eq_krawtchoukPolynomial (d i k : ℕ) {β : ℝ}
    (hs : Real.sin (β / 2) ≠ 0) :
    wignerSmallD d i k β * Real.cos (β / 2) ^ d =
      (-1) ^ k * √((d.choose i : ℝ) * d.choose k) * Real.sin (β / 2) ^ (i + k) *
        Real.cos (β / 2) ^ (2 * d - i - k) * krawtchoukPolynomial d i (Real.sin (β / 2) ^ 2) k := by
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
  · exact wignerSmallD_mul_cos_pow_eq_krawtchoukPolynomial_of_le hki hi hs
  rw [wignerSmallD_swap, mul_assoc,
    wignerSmallD_mul_cos_pow_eq_krawtchoukPolynomial_of_le hik hk hs,
    krawtchoukPolynomial_comm d i, Nat.sub_right_comm (2 * d) k i, add_comm k i,
    mul_comm (d.choose k : ℝ), pow_add]
  have hsign : (-1 : ℝ) ^ i * (-1) ^ i = 1 := neg_one_pow_mul_neg_one_pow i
  grind only

/-- **Matrix elements as Krawtchouk polynomials of the column index.** For `i, k ≤ d` and
`s = sin(β/2) ≠ 0` (for instance `0 < β < π`), with `c = cos(β/2)`:
`d_{ik}(β) c^d = (-1)^k d! / √(i! k! (d-i)! (d-k)!) s^{i+k} c^{2d-i-k} K_i(k; s², d)`. -/
theorem wignerSmallD_eq_krawtchouk (d i k : ℕ) (hi : i ≤ d) (hk : k ≤ d) {β : ℝ}
    (hs : Real.sin (β / 2) ≠ 0) :
    wignerSmallD d i k β * Real.cos (β / 2) ^ d =
      (-1) ^ k * d.factorial /
          Real.sqrt (i.factorial * k.factorial * (d - i).factorial * (d - k).factorial) *
        Real.sin (β / 2) ^ (i + k) * Real.cos (β / 2) ^ (2 * d - i - k) *
        krawtchoukPolynomial d i (Real.sin (β / 2) ^ 2) k := by
  rw [wignerSmallD_mul_cos_pow_eq_krawtchoukPolynomial d i k hs, mul_div_assoc]
  congr 4
  rw [Nat.cast_choose ℝ hi, Nat.cast_choose ℝ hk, div_mul_div_comm, Real.sqrt_div (by positivity),
    Real.sqrt_mul_self (by positivity)]
  congr 2
  ring

/-- Convert a weighted Krawtchouk product into a product of small `d`-matrix entries. -/
private theorem krawtchouk_weight_mul_eq_wignerSmallD_mul (N s q x : ℕ)
    (hs : s ≤ N) (hq : q ≤ N) {p β : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hsin : Real.sin (β / 2) = √p) (hcos : Real.cos (β / 2) = √(1 - p)) :
    (N.choose x : ℝ) * p ^ x * (1 - p) ^ (N - x) *
        krawtchoukPolynomial N s p x * krawtchoukPolynomial N q p x =
      ((-1) ^ (s + q) * √(1 - p) ^ (2 * N) /
        (√((N.choose s : ℝ) * N.choose q) * √p ^ (s + q) * √(1 - p) ^ (2 * N - s - q))) *
          (wignerSmallD N x s β * wignerSmallD N x q β) := by
  rcases lt_or_ge N x with hx | hx
  · simp [Nat.choose_eq_zero_of_lt hx, wignerSmallD_eq_zero_of_lt_left hx]
  have hs0 : 0 < √p := Real.sqrt_pos.2 hp.1
  have hc0 : 0 < √(1 - p) := Real.sqrt_pos.2 (by linarith [hp.2])
  have h1p : 1 - p ≠ 0 := by linarith [hp.2]
  -- `(-1)^(s + q) = ((-1)^s)⁻¹ ((-1)^q)⁻¹`, so that `field_simp` cancels the signs below.
  rw [pow_add (-1 : ℝ) s q, ← inv_neg_one_pow s, ← inv_neg_one_pow q]
  have h₁ := wignerSmallD_mul_cos_pow_eq_krawtchoukPolynomial N x s (hsin ▸ hs0.ne')
  have h₂ := wignerSmallD_mul_cos_pow_eq_krawtchoukPolynomial N x q (hsin ▸ hs0.ne')
  rw [hsin, hcos, Real.sq_sqrt hp.1.le, krawtchoukPolynomial_comm N x] at h₁ h₂
  rw [← eq_div_iff (pow_ne_zero _ hc0.ne')] at h₁ h₂
  have hCx := Real.mul_self_sqrt (Nat.cast_nonneg (N.choose x) : (0 : ℝ) ≤ N.choose x)
  simp only [h₁, h₂, Real.sqrt_mul (Nat.cast_nonneg _), Nat.sub_sub]
  rw [pow_sub₀ _ hc0.ne' (by omega : x + s ≤ 2 * N), pow_sub₀ _ hc0.ne' (by omega : x + q ≤ 2 * N),
    pow_sub₀ _ hc0.ne' (by omega : s + q ≤ 2 * N), pow_sub₀ _ h1p hx,
    Real.pow_eq_sqrt_pow_two_mul hp.1.le, Real.pow_eq_sqrt_pow_two_mul (sub_nonneg.2 hp.2.le),
    Real.pow_eq_sqrt_pow_two_mul (sub_nonneg.2 hp.2.le) x]
  conv_lhs => rw [← hCx]
  have hCs : √(N.choose s : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 (Nat.choose_pos hs))
  have hCq : √(N.choose q : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 (Nat.choose_pos hq))
  field_simp
  ring

/-- **Krawtchouk orthogonality, from unitarity.** For `0 < p < 1` and `s, q ≤ N`,
`Σ_x C(N, x) p^x (1 - p)^{N-x} K_s(x) K_q(x) = δ_{sq} ((1 - p)/p)^s / C(N, s)`: the columns of the
orthogonal matrix `d^{N/2}(β)` with `sin² (β/2) = p` are orthonormal. -/
theorem krawtchouk_orthogonal (N s q : ℕ) (hs : s ≤ N) (hq : q ≤ N) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) :
    ∑ x ∈ Finset.range (N + 1), (N.choose x : ℝ) * p ^ x * (1 - p) ^ (N - x) *
        krawtchoukPolynomial N s p x * krawtchoukPolynomial N q p x =
      if s = q then ((1 - p) / p) ^ s / N.choose s else 0 := by
  -- The angle `β = 2 arcsin √p` has `sin (β/2) = √p` and `cos (β/2) = √(1 - p)`.
  set β := 2 * Real.arcsin √p
  have hβ : β / 2 = Real.arcsin √p := by ring
  have hsin : Real.sin (β / 2) = √p := by
    rw [hβ, Real.sin_arcsin (by linarith [Real.sqrt_nonneg p])
      (Real.sqrt_le_one.2 hp.2.le)]
  have hcos : Real.cos (β / 2) = √(1 - p) := by
    rw [hβ, Real.cos_arcsin, Real.sq_sqrt hp.1.le]
  have hc0 : 0 < √(1 - p) := Real.sqrt_pos.2 (by linarith [hp.2])
  set R : ℝ := (-1) ^ (s + q) * √(1 - p) ^ (2 * N) /
    (√((N.choose s : ℝ) * N.choose q) * √p ^ (s + q) * √(1 - p) ^ (2 * N - s - q))
  have hterm : ∀ x ∈ range (N + 1), (N.choose x : ℝ) * p ^ x * (1 - p) ^ (N - x) *
      krawtchoukPolynomial N s p x * krawtchoukPolynomial N q p x =
        R * (wignerSmallD N x s β * wignerSmallD N x q β) := fun x _ ↦
    krawtchouk_weight_mul_eq_wignerSmallD_mul N s q x hs hq hp hsin hcos
  rw [sum_congr rfl hterm, ← mul_sum, sum_wignerSmallD_mul_wignerSmallD N s q hs]
  split_ifs with hsq
  · subst hsq
    have hC : (N.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hs).ne'
    simp only [R, mul_one]
    rw [Real.sqrt_mul_self (Nat.cast_nonneg _), Nat.sub_sub,
      pow_sub₀ _ hc0.ne' (by omega : s + s ≤ 2 * N), ← two_mul, pow_mul, neg_one_sq, one_pow,
      div_pow, Real.pow_eq_sqrt_pow_two_mul hp.1.le,
      Real.pow_eq_sqrt_pow_two_mul (sub_nonneg.2 hp.2.le)]
    field_simp
  · rw [mul_zero]

end TauCeti.SU2
