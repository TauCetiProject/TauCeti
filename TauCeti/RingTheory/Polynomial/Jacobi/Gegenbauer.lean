/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.RingTheory.Polynomial.Jacobi.Derivative
import TauCeti.RingTheory.Polynomial.Pochhammer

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

We also prove the derivative formula `d/dX C_{n+1}^{(λ)} = 2λ C_n^{(λ+1)}`
(`Polynomial.derivative_gegenbauer`) and its iterates, the value `C_n^{(λ)}(1) = (2λ)_n / n!`
(`Polynomial.eval_one_gegenbauer`), from the identity `X C_{n+1}' = (n + 1) C_{n+1} + C_n'`
(`Polynomial.X_mul_derivative_gegenbauer_succ`), and
the expansion about `1`,
`C_n^{(λ)}(1 + u) = ∑_{k ≤ n} 2^k (λ)_k (2λ + 2k)_{n-k} uᵏ / (k! (n - k)!)`
(`Polynomial.eval_one_add_gegenbauer`), the Taylor expansion of `C_n^{(λ)}` at `1`, which is the
hypergeometric form `C_n^{(λ)}(x) = (2λ)_n / n! ₂F₁(-n, n + 2λ; λ + 1/2; (1 - x)/2)`
with the Pochhammer symbols multiplied out. The hypergeometric expression requires
`(λ + 1/2)_k ≠ 0` for `0 ≤ k ≤ n`; the polynomial expansion holds at the exceptional
parameters as well.

`Polynomial.derivative_gegenbauer_succ_eq` is the identity
`C_{n+1}' = X C_n' + (n + 2λ) C_n`.
The identity for `(1 - X²) C_n'` is
`Polynomial.one_sub_X_sq_mul_derivative_gegenbauer`, and the relation between the
higher derivatives of consecutive polynomials is
`Polynomial.two_mul_iterate_derivative_gegenbauer_succ`.
The three-term recurrence (DLMF 18.9.1) is `Polynomial.gegenbauer_add_two`, and
`Polynomial.map_gegenbauer` is the compatibility with ring homomorphisms.

The comparison with symmetric Jacobi polynomials
(`Polynomial.ascPochhammer_smeval_smul_gegenbauer`, DLMF 18.7.1) holds even when the
normalizing factors are zero divisors. As in `Polynomial.jacobi_succ_contiguous_right`,
we compare derivatives and values at `1`. Over a field, `Polynomial.gegenbauer_eq_smul_jacobi`
gives the usual quotient whenever the denominator is nonzero.
At parameter `1/2` we recover the Legendre polynomial (DLMF 18.7.9), whose successive
derivatives are odd double factorials times Gegenbauer polynomials.

Reference: NIST Digital Library of Mathematical Functions, equation 18.5.10 (the sum),
Table 18.3.1 (the leading coefficient), Table 18.6.1 (the value at `1`), 18.9.1 (the recurrence),
18.9.19 (the derivative) and 18.5.9 (the hypergeometric form), <https://dlmf.nist.gov/18>.
-/

public section

open Finset
open scoped Nat
open TauCeti (ascPochhammer_succ_eval_left)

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

/-- `coeff_gegenbauer` indexed by the coefficient `j` and the step `k` down from the top. -/
private theorem coeff_gegenbauer_add_two_mul (lam : R) (j k : ℕ) :
    (gegenbauer lam (j + 2 * k)).coeff j =
      (-1 : R) ^ k * (((2 : ℚ) ^ j / (k ! * j !)) • (ascPochhammer R (j + k)).eval lam) := by
  have h := coeff_gegenbauer lam (n := j + 2 * k) (k := k) (by omega)
  rwa [show j + 2 * k - 2 * k = j by omega, show j + 2 * k - k = j + k by omega,
    ← eval_eq_smeval] at h

/-- The coefficient of `Xᵐ` in `Cₙ^{(λ)}` vanishes unless `n = m + 2k` for some `k`. -/
private theorem coeff_gegenbauer_eq_zero_of_forall (lam : R) {n m : ℕ}
    (h : ∀ k, n ≠ m + 2 * k) : (gegenbauer lam n).coeff m = 0 := by
  rcases lt_or_ge n m with hnm | hmn
  · exact coeff_gegenbauer_of_lt lam hnm
  · exact coeff_gegenbauer_eq_zero_of_mod_two_ne lam fun hp ↦ h ((n - m) / 2) (by omega)

/-- **Derivative** of a Gegenbauer polynomial: `d/dX C_{n+1}^{(λ)} = 2λ C_n^{(λ+1)}`
(DLMF 18.9.19). -/
@[simp]
theorem derivative_gegenbauer (lam : R) (n : ℕ) :
    derivative (gegenbauer lam (n + 1)) = C (2 * lam) * gegenbauer (lam + 1) n := by
  ext m
  rw [coeff_derivative, coeff_C_mul]
  by_cases h : ∃ k, n = m + 2 * k
  · obtain ⟨k, rfl⟩ := h
    rw [show m + 2 * k + 1 = m + 1 + 2 * k by omega, coeff_gegenbauer_add_two_mul,
      coeff_gegenbauer_add_two_mul, show m + 1 + k = m + k + 1 by omega,
      ascPochhammer_succ_eval_left]
    simp only [Algebra.smul_def]
    have hq : algebraMap ℚ R ((2 : ℚ) ^ (m + 1) / (k ! * (m + 1)!)) * ((m : R) + 1) =
        2 * algebraMap ℚ R ((2 : ℚ) ^ m / (k ! * m !)) := by
      have h : (2 : ℚ) ^ (m + 1) / (k ! * (m + 1)!) * ((m : ℚ) + 1) =
          2 * ((2 : ℚ) ^ m / (k ! * m !)) := by
        rw [Nat.factorial_succ]
        push_cast
        field_simp
        ring
      simpa [map_ofNat] using congrArg (algebraMap ℚ R) h
    linear_combination ((-1 : R) ^ k * (lam * (ascPochhammer R (m + k)).eval (lam + 1))) * hq
  · push Not at h
    rw [coeff_gegenbauer_eq_zero_of_forall lam (fun k hk ↦ h k (by omega)),
      coeff_gegenbauer_eq_zero_of_forall (lam + 1) h, zero_mul, mul_zero]

/-- The Euler-type identity `X C_{n+1}' = (n + 1) C_{n+1} + C_n'`. -/
theorem X_mul_derivative_gegenbauer_succ (lam : R) (n : ℕ) :
    X * derivative (gegenbauer lam (n + 1)) =
      C ((n : R) + 1) * gegenbauer lam (n + 1) + derivative (gegenbauer lam n) := by
  ext m
  rw [coeff_add, coeff_C_mul, coeff_derivative, coeff_X_mul_derivative]
  by_cases h : ∃ k, n + 1 = m + 2 * k
  · obtain ⟨k, hk⟩ := h
    rcases k with _ | k
    · obtain rfl : m = n + 1 := by omega
      rw [coeff_gegenbauer_of_lt lam (by omega : n < n + 1 + 1), zero_mul, add_zero]
      push_cast
      ring
    · obtain rfl : n = m + 1 + 2 * k := by omega
      rw [show m + 1 + 2 * k + 1 = m + 2 * (k + 1) by omega, coeff_gegenbauer_add_two_mul,
        coeff_gegenbauer_add_two_mul, show m + 1 + k = m + (k + 1) by omega]
      simp only [Algebra.smul_def]
      have hq : (2 * (k : R) + 2) * algebraMap ℚ R ((2 : ℚ) ^ m / ((k + 1)! * m !)) =
          ((m : R) + 1) * algebraMap ℚ R ((2 : ℚ) ^ (m + 1) / (k ! * (m + 1)!)) := by
        have h : (2 * (k : ℚ) + 2) * ((2 : ℚ) ^ m / ((k + 1)! * m !)) =
            ((m : ℚ) + 1) * ((2 : ℚ) ^ (m + 1) / (k ! * (m + 1)!)) := by
          rw [Nat.factorial_succ, Nat.factorial_succ]
          push_cast
          field_simp
          ring
        simpa [map_ofNat] using congrArg (algebraMap ℚ R) h
      push_cast
      linear_combination (-1 : R) ^ k * (ascPochhammer R (m + (k + 1))).eval lam * hq
  · push Not at h
    rw [coeff_gegenbauer_eq_zero_of_forall lam h,
      coeff_gegenbauer_eq_zero_of_forall lam (fun k hk ↦ h (k + 1) (by omega))]
    ring

/-- The identity `C_{n+1}' = X C_n' + (n + 2λ) C_n`. -/
theorem derivative_gegenbauer_succ_eq (lam : R) (n : ℕ) :
    derivative (gegenbauer lam (n + 1)) =
      X * derivative (gegenbauer lam n) + C ((n : R) + 2 * lam) * gegenbauer lam n := by
  rw [derivative_gegenbauer]
  ext m
  rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul_derivative]
  by_cases h : ∃ k, n = m + 2 * k
  · obtain ⟨k, rfl⟩ := h
    rw [coeff_gegenbauer_add_two_mul, coeff_gegenbauer_add_two_mul]
    simp only [Algebra.smul_def]
    have hp := ascPochhammer_eval_succ (m + k) lam
    push_cast at hp ⊢
    linear_combination
      2 * (-1 : R) ^ k * algebraMap ℚ R ((2 : ℚ) ^ m / (k ! * m !)) *
        hp
  · push Not at h
    rw [coeff_gegenbauer_eq_zero_of_forall (lam + 1) h, coeff_gegenbauer_eq_zero_of_forall lam h]
    ring

/-- The identity relating `(1 - X²) Cₙ′` to two consecutive Gegenbauer polynomials. -/
theorem one_sub_X_sq_mul_derivative_gegenbauer (lam : R) (n : ℕ) :
    (1 - X ^ 2) * derivative (gegenbauer lam n) =
      C ((n : R) + 2 * lam) * X * gegenbauer lam n -
        C ((n : R) + 1) * gegenbauer lam (n + 1) := by
  linear_combination X * derivative_gegenbauer_succ_eq lam n -
    X_mul_derivative_gegenbauer_succ lam n

/-- A recurrence for the higher derivatives of two consecutive Gegenbauer polynomials. -/
theorem two_mul_iterate_derivative_gegenbauer_succ (lam : R) (n k : ℕ) :
    C (2 * ((n : R) + 1)) * derivative^[k + 1] (gegenbauer lam (n + 1)) =
      C (2 * ((n : R) + k + lam) + 3) * X * derivative^[k + 1] (gegenbauer lam n) +
        C (((n : R) + k + 2) * ((n : R) + k + 2 * lam)) * derivative^[k] (gegenbauer lam n) -
        (1 - X ^ 2) * derivative^[k + 2] (gegenbauer lam n) := by
  induction k with
  | zero =>
    have hd := congrArg derivative (one_sub_X_sq_mul_derivative_gegenbauer lam n)
    have hs := derivative_gegenbauer_succ_eq lam n
    simp only [derivative_mul, derivative_sub, derivative_pow, derivative_X, derivative_C,
      derivative_one, zero_mul, zero_add, mul_one] at hd
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, Nat.cast_zero,
      add_zero]
    simp only [map_add, map_mul, map_natCast, map_ofNat, map_one] at hd hs ⊢
    linear_combination hd + ((n : R[X]) + 1) * hs
  | succ k ih =>
    have hd := congrArg derivative ih
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_pow, derivative_X,
      derivative_C, derivative_one, zero_mul, zero_add, mul_one] at hd
    simp only [Function.iterate_succ_apply'] at hd ⊢
    push_cast
    simp only [map_add, map_mul, map_natCast, map_ofNat, map_one] at hd ⊢
    linear_combination hd

/-- **Three-term recurrence** of the Gegenbauer polynomials (DLMF 18.9.1):
`(n + 2) C_{n+2}^{(λ)} = 2 (n + 1 + λ) X C_{n+1}^{(λ)} - (n + 2λ) C_n^{(λ)}`. -/
theorem gegenbauer_add_two (lam : R) (n : ℕ) :
    C ((n : R) + 2) * gegenbauer lam (n + 2) =
      C (2 * ((n : R) + 1 + lam)) * X * gegenbauer lam (n + 1) -
        C ((n : R) + 2 * lam) * gegenbauer lam n := by
  have h₁ := X_mul_derivative_gegenbauer_succ lam (n + 1)
  have h₂ := X_mul_derivative_gegenbauer_succ lam n
  have h₃ := derivative_gegenbauer_succ_eq lam (n + 1)
  have h₄ := derivative_gegenbauer_succ_eq lam n
  push_cast at h₁ h₃
  simp only [map_add, map_mul, map_one, map_ofNat] at h₁ h₂ h₃ h₄ ⊢
  linear_combination -h₁ + X * h₂ + X * h₃ - h₄

/-- A ring homomorphism maps Gegenbauer polynomials to Gegenbauer polynomials. -/
@[simp]
theorem map_gegenbauer {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (lam : R) (n : ℕ) :
    (gegenbauer lam n).map f = gegenbauer (f lam) n := by
  have h (j : ℕ) : f ((ascPochhammer R j).eval lam) = (ascPochhammer S j).eval (f lam) := by
    rw [← ascPochhammer_map f, eval_map, eval₂_hom]
  simp only [gegenbauer_def, Polynomial.map_sum, Polynomial.map_smul, ← eval_eq_smeval, map_mul,
    map_rat_smul, h, map_pow, map_neg, map_one, Polynomial.map_pow, Polynomial.map_mul, map_X,
    map_ofNat, Polynomial.map_ofNat]

/-- **Value at one**: `C_n^{(λ)}(1) = (2λ)_n / n!` (DLMF Table 18.6.1). -/
@[simp]
theorem eval_one_gegenbauer (lam : R) (n : ℕ) :
    (gegenbauer lam n).eval 1 = ((1 : ℚ) / n !) • (ascPochhammer R n).smeval (2 * lam) := by
  induction n using Nat.strong_induction_on generalizing lam with
  | _ n ih =>
  rcases n with _ | _ | n
  · simp
  · simp
  -- `1 / (m + 1)! = (1 / m!) (1 / (m + 1))` and `(1 / (m + 1)) (m + 1) = 1` in `R`
  have hfac (m : ℕ) : algebraMap ℚ R (1 / (m + 1)!) =
      algebraMap ℚ R (1 / m !) * algebraMap ℚ R (1 / (m + 1)) := by
    rw [← map_mul, Nat.factorial_succ]
    congr 1
    push_cast
    field_simp
  have hinv (m : ℕ) : algebraMap ℚ R (1 / (m + 1)) * ((m : R) + 1) = 1 := by
    have h : (1 / ((m : ℚ) + 1)) * ((m : ℚ) + 1) = 1 := div_mul_cancel₀ _ (by positivity)
    simpa using congrArg (algebraMap ℚ R) h
  -- `(n + 2) C_{n+2}(1) = C_{n+2}'(1) - C_{n+1}'(1) = 2λ (C_{n+1}^{(λ+1)}(1) - C_n^{(λ+1)}(1))`
  have hE := congrArg (eval 1) (X_mul_derivative_gegenbauer_succ lam (n + 1))
  simp only [eval_mul, eval_X, one_mul, eval_add, eval_C, derivative_gegenbauer] at hE
  rw [ih (n + 1) (by omega), ih n (by omega)] at hE
  simp only [← eval_eq_smeval, Algebra.smul_def] at hE ⊢
  rw [ascPochhammer_succ_eval, show 2 * (lam + 1) = 2 * lam + 1 + 1 by ring] at hE
  rw [hfac n] at hE
  rw [ascPochhammer_succ_eval_left, ascPochhammer_succ_eval_left,
    hfac (n + 1), hfac n]
  have h1 := hinv n
  have h2 := hinv (n + 1)
  push_cast at hE h2 ⊢
  set A := (ascPochhammer R n).eval (2 * lam + 1 + 1)
  linear_combination (-(gegenbauer lam (n + 2)).eval 1) * h2 -
    algebraMap ℚ R (1 / ((n : ℚ) + 1 + 1)) * hE + algebraMap ℚ R (1 / ((n : ℚ) + 1 + 1)) *
      (2 * lam) * algebraMap ℚ R (1 / (n ! : ℚ)) * A * h1

/-- **Iterated derivative**: `(d/dX)^k C_{j+k}^{(λ)} = 2^k (λ)_k C_j^{(λ+k)}`. -/
theorem iterate_derivative_gegenbauer (lam : R) (k j : ℕ) :
    derivative^[k] (gegenbauer lam (j + k)) =
      C (2 ^ k * (ascPochhammer R k).smeval lam) * gegenbauer (lam + k) j := by
  induction k generalizing lam with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ← add_assoc, derivative_gegenbauer, iterate_derivative_C_mul,
      ih, ← mul_assoc, ← C_mul, ← eval_eq_smeval, ← eval_eq_smeval, ascPochhammer_succ_eval_left]
    push_cast
    ring_nf

/-- **Expansion about one**: `C_n^{(λ)}(1 + u) = ∑_{k ≤ n} 2^k (λ)_k (2λ + 2k)_{n-k} uᵏ /
(k! (n - k)!)`, the Taylor expansion at `1` (DLMF 18.5.9 in the variable `u = x - 1`). -/
theorem eval_one_add_gegenbauer (lam u : R) (n : ℕ) :
    (gegenbauer lam n).eval (1 + u) = ∑ k ∈ range (n + 1),
      ((1 : ℚ) / (k ! * (n - k)!)) • (2 ^ k * (ascPochhammer R k).smeval lam *
        (ascPochhammer R (n - k)).smeval (2 * lam + 2 * k)) * u ^ k := by
  rw [add_comm, ← taylor_eval, eval_eq_sum_range' (n := n + 1)
    (by rw [natDegree_taylor]; exact Nat.lt_succ_of_le (natDegree_gegenbauer_le lam n))]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
  have hh : hasseDeriv k (gegenbauer lam n) =
      ((1 : ℚ) / k !) • derivative^[k] (gegenbauer lam n) := by
    rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      one_div_mul_cancel (by positivity), one_smul]
  rw [taylor_coeff, hh, ← Nat.sub_add_cancel hkn, iterate_derivative_gegenbauer,
    Nat.sub_add_cancel hkn, eval_smul, eval_mul, eval_C, eval_one_gegenbauer]
  simp only [Algebra.smul_def, map_mul, one_div, mul_inv, mul_add]
  ring

/-- The Gegenbauer–Jacobi identity (DLMF 18.7.1) with the denominator cleared.
It holds over every commutative rational algebra, including at degenerate parameters. -/
theorem ascPochhammer_smeval_smul_gegenbauer (lam : R) (n : ℕ) :
    (ascPochhammer R n).smeval (lam + algebraMap ℚ R (1 / 2)) • gegenbauer lam n =
      (ascPochhammer R n).smeval (2 * lam) •
        jacobi (lam - algebraMap ℚ R (1 / 2)) (lam - algebraMap ℚ R (1 / 2)) n := by
  have : HasUniqueDiv R := .of_module_rat R
  let h := algebraMap ℚ R (1 / 2)
  have hh : 2 * h = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  simp only [← eval_eq_smeval]
  induction n generalizing lam with
  | zero => simp
  | succ n ih =>
    have hshift : lam - h + 1 = lam + h := by linear_combination -hh
    refine eq_of_derivative_eq_of_eval_eq 1 ?_ ?_
    · -- Absorb the Jacobi derivative factor into (2λ)_{n+1}, then split off
      -- the first two factors of (2λ)_{n+2} to shift λ to λ + 1.
      have hscale : (ascPochhammer R (n + 1)).eval (2 * lam) *
          (h * (n + (lam - h) + (lam - h) + 2)) =
          (lam + h) * (2 * lam) * (ascPochhammer R n).eval (2 * (lam + 1)) := by
        have harg : n + (lam - h) + (lam - h) + 2 = 2 * lam + ((n + 1 : ℕ) : R) := by
          push_cast
          linear_combination -hh
        have htwo : 2 * (lam + 1) = 2 * lam + 1 + 1 := by ring
        have hhalf : (2 * lam + 1) * h = lam + h := by linear_combination lam * hh
        have hpoch := (ascPochhammer_eval_succ (n + 1) (2 * lam)).symm
        rw [ascPochhammer_succ_eval_left n (2 * lam + 1)] at hpoch
        rw [harg, htwo]
        linear_combination h * hpoch +
          (2 * lam) * (ascPochhammer R n).eval (2 * lam + 1 + 1) * hhalf
      have hrec := ih (lam + 1)
      rw [← add_right_comm lam h 1, ← sub_add_eq_add_sub] at hrec
      simp only [derivative_smul, derivative_gegenbauer, derivative_jacobi, ← smul_eq_C_mul,
        Algebra.smul_def (1 / 2 : ℚ), Polynomial.algebraMap_apply]
      rw [ascPochhammer_succ_eval_left n (lam + h), mul_smul]
      rw [smul_comm _ (2 * lam), hrec]
      simp only [smul_smul]
      congr 1
      linear_combination -hscale
    · rw [eval_smul, eval_smul, eval_one_gegenbauer, eval_one_jacobi, hshift]
      simp only [eval_eq_smeval, smul_eq_mul, Algebra.smul_def]
      ring

/-- The Gegenbauer polynomial as a multiple of the symmetric Jacobi polynomial over a
field of characteristic zero, provided the normalizing denominator is nonzero. -/
theorem gegenbauer_eq_smul_jacobi {K : Type*} [Field K] [CharZero K] (lam : K) (n : ℕ)
    (hne : (ascPochhammer K n).eval (lam + 1 / 2) ≠ 0) :
    gegenbauer lam n =
      ((ascPochhammer K n).eval (2 * lam) / (ascPochhammer K n).eval (lam + 1 / 2)) •
        jacobi (lam - 1 / 2) (lam - 1 / 2) n := by
  rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ hne]
  simpa only [← eval_eq_smeval, map_div₀, map_one, map_ofNat] using
    ascPochhammer_smeval_smul_gegenbauer lam n

/-- The Gegenbauer polynomial with parameter `1/2` is the Legendre polynomial
in Jacobi normalization (DLMF 18.7.1 and 18.7.9). -/
theorem gegenbauer_half_eq_jacobi (n : ℕ) :
    gegenbauer (algebraMap ℚ R (1 / 2)) n = jacobi (0 : R) 0 n := by
  have : HasUniqueDiv R[X] := .of_module_rat R[X]
  apply HasUniqueDiv.nsmul_right_injective n.factorial_ne_zero
  have hh : 2 * algebraMap ℚ R (1 / 2) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  simpa only [← two_mul, hh, sub_self, ← eval_eq_smeval, ascPochhammer_eval_one,
    Nat.cast_smul_eq_nsmul] using ascPochhammer_smeval_smul_gegenbauer (algebraMap ℚ R (1 / 2)) n

/-- The `k`-th derivative of the Legendre polynomial of degree `j + k` is
`(2k-1)‼ Cⱼ^{(k+1/2)}`. At `k = 0` the empty product is represented by `0‼ = 1`. -/
theorem iterate_derivative_jacobi_zero_zero_eq_gegenbauer (k j : ℕ) :
    derivative^[k] (jacobi (0 : R) 0 (j + k)) =
      C ((2 * k - 1)‼ : R) * gegenbauer (k + algebraMap ℚ R (1 / 2)) j := by
  have hodd : 2 ^ k * (ascPochhammer ℚ k).eval (1 / 2) = ((2 * k - 1)‼ : ℚ) := by
    rw [TauCeti.two_pow_mul_ascPochhammer_eval_div_two]
    cases k with
    | zero => norm_num [Nat.doubleFactorial]
    | succ k =>
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.doubleFactorial_eq_prod_odd,
        prod_range_succ']
      simp
  have hscale : 2 ^ k * (ascPochhammer R k).smeval (algebraMap ℚ R (1 / 2)) =
      ((2 * k - 1)‼ : R) := by
    rw [← eval_eq_smeval, ← ascPochhammer_map (algebraMap ℚ R), eval_map, eval₂_hom]
    simpa only [map_mul, map_pow, map_ofNat, map_natCast] using congrArg (algebraMap ℚ R) hodd
  rw [← gegenbauer_half_eq_jacobi, iterate_derivative_gegenbauer, hscale, add_comm _ (k : R)]

/-- The coefficient of `Xʲ`, `j ≤ n`, in the Legendre polynomial `Pₙ = Pₙ^{(0,0)}` is nonzero when
`n − j` is even, over every nontrivial commutative `ℚ`-algebra. -/
theorem coeff_jacobi_zero_zero_ne_zero [Nontrivial R]
    {n j : ℕ} (hj : j ≤ n) (h : Even (n - j)) : (jacobi (0 : R) 0 n).coeff j ≠ 0 := by
  obtain ⟨k, hk⟩ := h
  have hjk : j = n - 2 * k := by omega
  have hasc : (ascPochhammer R (n - k)).smeval (algebraMap ℚ R (1 / 2)) ≠ 0 := by
    rw [← eval_eq_smeval, ascPochhammer_eval₂ (algebraMap ℚ R), eval₂_at_apply]
    exact (_root_.map_ne_zero _).2 (ascPochhammer_pos _ _ (by norm_num)).ne'
  -- the coefficient of `Cₙ^{(1/2)}` is `(-1)ᵏ 2ⁿ⁻²ᵏ (1/2)ₙ₋ₖ / (k! (n − 2k)!)`
  rw [← gegenbauer_half_eq_jacobi, hjk, coeff_gegenbauer _ (by omega)]
  exact (isUnit_one.neg.pow k).mul_right_eq_zero.not.2 (smul_ne_zero (by positivity) hasc)

end Polynomial
