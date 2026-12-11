/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Smeval
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Tactic.Positivity

/-!
# Gegenbauer polynomials

The Gegenbauer (ultraspherical) polynomial `Polynomial.gegenbauer lam n` is defined over any
commutative `ℚ`-algebra by the explicit sum

`Cₙ^{(λ)}(X) = ∑_{k ≤ n/2} (-1)^k (λ)_{n-k} (2X)^{n-2k} / (k! (n-2k)!)`.

Here `(λ)_j` is a rising factorial and rational factors act through the algebra structure.
In particular the definition makes sense even when the parameter causes the degree to drop.
We prove the coefficient and degree formulas, including the exact degree throughout the real
orthogonality range `-1/2 < λ`, `λ ≠ 0`, and the vanishing at `λ = 0` in positive degree.
These degree formulas allow the family to be used in polynomial completeness arguments.

Reference: NIST Digital Library of Mathematical Functions, equation 18.5.10 (the sum) and
Table 18.3.1 (the leading coefficient), <https://dlmf.nist.gov/18>.
-/

public section

open Finset

namespace Polynomial

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The Gegenbauer polynomial `Cₙ^{(λ)}`, defined by its explicit sum (DLMF 18.5.10).
The factorial denominators are inverted in `ℚ`; no parameter-dependent division is used. -/
noncomputable def gegenbauer (lam : R) (n : ℕ) : R[X] :=
  ∑ k ∈ range (n / 2 + 1),
    ((-1 : R) ^ k * (((1 : ℚ) / (k.factorial * (n - 2 * k).factorial)) •
      (ascPochhammer R (n - k)).smeval lam)) • (C 2 * X) ^ (n - 2 * k)

/-- The explicit sum defining the Gegenbauer polynomial, with factorial denominators in `ℚ`. -/
theorem gegenbauer_def (lam : R) (n : ℕ) :
    gegenbauer lam n = ∑ k ∈ range (n / 2 + 1),
      ((-1 : R) ^ k * (((1 : ℚ) / (k.factorial * (n - 2 * k).factorial)) •
        (ascPochhammer R (n - k)).smeval lam)) • (C 2 * X) ^ (n - 2 * k) := by
  rw [gegenbauer]

/-- Each summand in the Gegenbauer polynomial contributes only to degree `n - 2*k`. -/
private theorem coeff_gegenbauer_sum (lam : R) (n m : ℕ) :
    (gegenbauer lam n).coeff m = ∑ k ∈ range (n / 2 + 1),
      if m = n - 2 * k then
        (-1 : R) ^ k * (((1 : ℚ) / (k.factorial * (n - 2 * k).factorial)) •
          (ascPochhammer R (n - k)).smeval lam) * 2 ^ (n - 2 * k)
      else 0 := by
  simp only [gegenbauer, finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, mul_pow,
    ← C_pow, coeff_C_mul_X_pow, smul_eq_mul, mul_ite, mul_zero]

/-- The coefficient of `X^(n-2*k)` in `Cₙ^{(λ)}` is
`(-1)^k 2^(n-2*k) (λ)_{n-k} / (k! (n-2*k)!)`. -/
theorem coeff_gegenbauer (lam : R) {n k : ℕ} (hk : k ≤ n / 2) :
    (gegenbauer lam n).coeff (n - 2 * k) =
      (-1 : R) ^ k * (((2 : ℚ) ^ (n - 2 * k) /
        (k.factorial * (n - 2 * k).factorial)) •
          (ascPochhammer R (n - k)).smeval lam) := by
  rw [coeff_gegenbauer_sum, sum_eq_single k]
  · simp only [ite_true]
    simp [Algebra.smul_def, div_eq_mul_inv, map_ofNat, mul_comm, mul_left_comm, mul_assoc]
  · intro j hj hjk
    have : n - 2 * k ≠ n - 2 * j := by
      have := mem_range.mp hj
      omega
    simp [this]
  · simp [mem_range, hk]

/-- Coefficients above the index of a Gegenbauer polynomial vanish. -/
@[simp]
theorem coeff_gegenbauer_of_lt (lam : R) {n m : ℕ} (h : n < m) :
    (gegenbauer lam n).coeff m = 0 := by
  rw [coeff_gegenbauer_sum]
  exact sum_eq_zero fun k _ => ite_eq_right (by omega)

/-- Only powers with the same parity as the index occur in a Gegenbauer polynomial. -/
@[simp]
theorem coeff_gegenbauer_eq_zero_of_mod_two_ne (lam : R) {n m : ℕ}
    (h : m % 2 ≠ n % 2) : (gegenbauer lam n).coeff m = 0 := by
  rw [coeff_gegenbauer_sum]
  apply sum_eq_zero
  intro k hk
  have := mem_range.mp hk
  exact ite_eq_right (by omega)

/-- A Gegenbauer polynomial has natural degree at most its index. -/
theorem natDegree_gegenbauer_le (lam : R) (n : ℕ) : (gegenbauer lam n).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ h => coeff_gegenbauer_of_lt lam h

/-- A Gegenbauer polynomial has degree at most its index, even at degenerate parameters. -/
theorem degree_gegenbauer_le (lam : R) (n : ℕ) : (gegenbauer lam n).degree ≤ n :=
  degree_le_of_natDegree_le (natDegree_gegenbauer_le lam n)

/-- The coefficient of `X^n` in `Cₙ^{(λ)}` is `2^n (λ)_n / n!` (DLMF Table 18.3.1). -/
@[simp]
theorem coeff_gegenbauer_self (lam : R) (n : ℕ) :
    (gegenbauer lam n).coeff n =
      ((2 : ℚ) ^ n / n.factorial) • (ascPochhammer R n).smeval lam := by
  simpa using coeff_gegenbauer lam (n := n) (k := 0) (Nat.zero_le _)

/-- `Cₙ^{(λ)}` has degree `n` when `(λ)_n` is nonzero. -/
theorem degree_gegenbauer (lam : R) (n : ℕ)
    (h : (ascPochhammer R n).smeval lam ≠ 0) : (gegenbauer lam n).degree = n := by
  apply degree_eq_of_le_of_coeff_ne_zero (degree_gegenbauer_le lam n)
  rw [coeff_gegenbauer_self]
  exact smul_ne_zero (by positivity) h

/-- `Cₙ^{(λ)}` has natural degree `n` when `(λ)_n` is nonzero. -/
theorem natDegree_gegenbauer (lam : R) (n : ℕ)
    (h : (ascPochhammer R n).smeval lam ≠ 0) : (gegenbauer lam n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_gegenbauer lam n h)

/-- The leading coefficient of a nondegenerate Gegenbauer polynomial is `2^n (λ)_n / n!`. -/
theorem leadingCoeff_gegenbauer (lam : R) (n : ℕ)
    (h : (ascPochhammer R n).smeval lam ≠ 0) :
    (gegenbauer lam n).leadingCoeff =
      ((2 : ℚ) ^ n / n.factorial) • (ascPochhammer R n).smeval lam := by
  rw [leadingCoeff, natDegree_gegenbauer lam n h, coeff_gegenbauer_self]

/-- For real `λ > -1`, excluding zero, the Gegenbauer polynomial has degree `n`.
This includes the orthogonality range `-1/2 < λ`.
The exclusion of zero is necessary, since all positive-index polynomials vanish there. -/
theorem degree_gegenbauer_real {lam : ℝ} (hlam : -1 < lam) (h0 : lam ≠ 0)
    (n : ℕ) : (gegenbauer lam n).degree = n := by
  apply degree_gegenbauer
  rw [← eval_eq_smeval, ne_eq, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hk⟩
  rcases k with _ | k
  · simp only [Nat.cast_zero, zero_eq_neg] at hk
    exact h0 hk
  · have hkpos : (1 : ℝ) ≤ (k + 1 : ℕ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    linarith

/-- The degree-zero Gegenbauer polynomial is `1`, including at parameter zero. -/
@[simp]
theorem gegenbauer_zero (lam : R) : gegenbauer lam 0 = 1 := by
  simp [gegenbauer]

/-- The first Gegenbauer polynomial is `2λX`. -/
@[simp]
theorem gegenbauer_one (lam : R) : gegenbauer lam 1 = C (2 * lam) * X := by
  simp [gegenbauer, smul_eq_C_mul, mul_left_comm, mul_assoc]

/-- The second Gegenbauer polynomial is `2λ(λ+1)X² - λ`. -/
theorem gegenbauer_two (lam : R) :
    gegenbauer lam 2 = C (2 * lam * (lam + 1)) * X ^ 2 - C lam := by
  have hq : algebraMap ℚ R ((2 : ℚ)⁻¹) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  have hs : (2 : ℚ)⁻¹ • (lam * (lam + 1) * 2 ^ 2) = 2 * lam * (lam + 1) := by
    calc
      _ = (algebraMap ℚ R ((2 : ℚ)⁻¹) * 2) * (2 * lam * (lam + 1)) := by
        rw [Algebra.smul_def]
        ring
      _ = _ := by rw [hq, one_mul]
  ext m
  rw [coeff_sub, coeff_C_mul]
  simp [coeff_gegenbauer_sum, sum_range_succ, ← eval_eq_smeval, ascPochhammer_succ_eval,
    coeff_C, hs, sub_eq_add_neg]
  split_ifs <;> simp_all

/-- At parameter zero, all positive-index Gegenbauer polynomials vanish. -/
@[simp]
theorem gegenbauer_zero_left {n : ℕ} (hn : n ≠ 0) : gegenbauer (0 : R) n = 0 := by
  unfold gegenbauer
  apply sum_eq_zero
  intro k hk
  have hnk : n - k ≠ 0 := by
    have := mem_range.mp hk
    omega
  simp [← eval_eq_smeval, hnk]

end Polynomial
