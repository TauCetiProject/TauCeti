/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Derivative

/-!
# Binomial moments and derivatives of Bernstein polynomials

The Bernstein polynomials `bernsteinPolynomial R n ν = C(n, ν) X ^ ν (1 - X) ^ (n - ν)` satisfy
`∑_{ν ≤ n} C(ν, k) • bernsteinPolynomial R n ν = C(n, k) • X ^ k` for every `k`. Mathlib has the
cases `k = 0` (`bernsteinPolynomial.sum`), `k = 1` (`bernsteinPolynomial.sum_smul`) and, in the
form `ν (ν - 1)`, `k = 2` (`bernsteinPolynomial.sum_mul_smul`).

For a Bernstein sum `∑_{ν ≤ n} c ν • bernsteinPolynomial R n ν` with arbitrary coefficients, the
`k`-th derivative is the falling factorial `n(n - 1)⋯(n - k + 1)` times the Bernstein sum of degree
`n - k` of the `k`-th forward differences of `c`
(`bernsteinPolynomial.iterate_derivative_sum_smul`), and the coefficient of `X ^ k` is `C(n, k)`
times the `k`-th forward difference of `c` at `0`
(`bernsteinPolynomial.sum_smul_eq_sum_fwdDiff`). Over an ordered commutative ring the Bernstein
basis is nonnegative on `[0, 1]` (`bernsteinPolynomial.eval_nonneg`).

The derivative of a Bernstein sum `∑_{ν ≤ n+1} c ν • bernsteinPolynomial R (n + 1) ν` is
`(n + 1) • ∑_{ν ≤ n} (c (ν + 1) - c ν) • bernsteinPolynomial R n ν`: differentiating lowers the
degree by one and replaces the coefficients by their forward differences. Over `ℝ` the Bernstein
basis is a partition of unity on `[0, 1]`, so this bounds the derivative of a Bernstein
approximation by the largest difference quotient of the sampled function. Each basis polynomial
satisfies `X (1 - X) b'ₙ,ᵥ = (ν - n X) bₙ,ᵥ`, the identity behind the recurrence of the central
moments of the Bernstein basis; differentiating it gives a three-term recurrence for the higher
derivatives of `bₙ,ᵥ`.

## Main statements

* `bernsteinPolynomial.succ_zero`, `bernsteinPolynomial.succ_succ`: the recurrence in the degree.
* `bernsteinPolynomial.succ_mul_succ_succ`, `bernsteinPolynomial.succ_sub_mul_succ`: the products of
  the basis polynomials with `X` and `1 - X`.
* `bernsteinPolynomial.sum_choose_smul`: the identity above, over a commutative ring.
* `bernsteinPolynomial.sum_eval`: the values of the Bernstein basis at a point sum to `1`.
* `bernsteinPolynomial.X_mul_one_sub_X_mul_derivative`: `X (1 - X) b'ₙ,ᵥ = (ν - n X) bₙ,ᵥ`.
* `bernsteinPolynomial.X_mul_one_sub_X_mul_iterate_derivative_add_two`: the three-term recurrence
  between consecutive derivatives of `bₙ,ᵥ`.
* `bernsteinPolynomial.derivative_sum_smul`: the derivative of a Bernstein sum.
* `bernsteinPolynomial.iterate_derivative_sum_smul`: the iterated derivatives of a Bernstein sum.
* `bernsteinPolynomial.sum_smul_eq_sum_fwdDiff`: the monomial coefficients of a Bernstein sum.
* `bernsteinPolynomial.eval_nonneg`: the Bernstein basis is nonnegative on `[0, 1]`.
* `bernsteinPolynomial.eval_pos`: the Bernstein basis is positive on `(0, 1)`.
-/

public section

open Polynomial Finset
open scoped fwdDiff

namespace bernsteinPolynomial

variable (R : Type*) [CommRing R]

/-- `bₙ₊₁,₀ = (1 - X) bₙ,₀`. -/
theorem succ_zero (n : ℕ) :
    bernsteinPolynomial R (n + 1) 0 = (1 - X) * bernsteinPolynomial R n 0 := by
  simp [bernsteinPolynomial, pow_succ']

/-- The recurrence `bₙ₊₁,ₖ₊₁ = X bₙ,ₖ + (1 - X) bₙ,ₖ₊₁` of the Bernstein basis polynomials. -/
theorem succ_succ (n k : ℕ) : bernsteinPolynomial R (n + 1) (k + 1) =
    X * bernsteinPolynomial R n k + (1 - X) * bernsteinPolynomial R n (k + 1) := by
  rcases lt_or_ge k n with h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
    have h1 : k + j + 1 + 1 - (k + 1) = j + 1 := by omega
    have h2 : k + j + 1 - k = j + 1 := by omega
    have h3 : k + j + 1 - (k + 1) = j := by omega
    simp only [bernsteinPolynomial, Nat.choose_succ_succ', Nat.cast_add, h1, h2, h3]
    ring
  · rw [eq_zero_of_lt R (Nat.lt_succ_of_le h), mul_zero, add_zero]
    simp only [bernsteinPolynomial, Nat.choose_succ_succ', Nat.choose_eq_zero_of_lt
      (Nat.lt_succ_of_le h), add_zero, Nat.succ_sub_succ, pow_succ]
    ring

/-- `(k + 1) bₙ₊₁,ₖ₊₁ = (n + 1) X bₙ,ₖ`. -/
theorem succ_mul_succ_succ (n k : ℕ) :
    ((k + 1 : ℕ) : R[X]) * bernsteinPolynomial R (n + 1) (k + 1) =
      ((n + 1 : ℕ) : R[X]) * X * bernsteinPolynomial R n k := by
  have h := congrArg (Nat.cast : ℕ → R[X]) (Nat.add_one_mul_choose_eq n k)
  rw [Nat.cast_mul, Nat.cast_mul] at h
  simp only [bernsteinPolynomial, Nat.succ_sub_succ]
  linear_combination -(X ^ (k + 1) * (1 - X) ^ (n - k)) * h

/-- `(n + 1 - k) bₙ₊₁,ₖ = (n + 1) (1 - X) bₙ,ₖ`. For `k > n` the truncated difference `n + 1 - k` is
`0` and both sides vanish. -/
theorem succ_sub_mul_succ (n k : ℕ) :
    ((n + 1 - k : ℕ) : R[X]) * bernsteinPolynomial R (n + 1) k =
      ((n + 1 : ℕ) : R[X]) * (1 - X) * bernsteinPolynomial R n k := by
  rcases lt_or_ge n k with h | h
  · rw [eq_zero_of_lt R h, Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_mul, mul_zero]
  have hc := congrArg (Nat.cast : ℕ → R[X]) (Nat.choose_mul_succ_eq n k)
  rw [Nat.cast_mul, Nat.cast_mul] at hc
  rw [bernsteinPolynomial, bernsteinPolynomial]
  have hp : (1 - X : R[X]) ^ (n + 1 - k) = (1 - X) ^ (n - k) * (1 - X) := by
    rw [Nat.succ_sub h, pow_succ]
  rw [hp]
  linear_combination -(X ^ k * (1 - X) ^ (n - k) * (1 - X)) * hc

/-- The values of the Bernstein basis of degree `n` at a point sum to `1`: the evaluated form of
Mathlib's `bernsteinPolynomial.sum`. -/
theorem sum_eval (n : ℕ) (x : R) :
    ∑ ν ∈ range (n + 1), (bernsteinPolynomial R n ν).eval x = 1 := by
  rw [← eval_finsetSum, bernsteinPolynomial.sum, eval_one]

/-- The binomial moments of the Bernstein polynomials:
`∑_{ν ≤ n} C(ν, k) • bernsteinPolynomial R n ν = C(n, k) • X ^ k`. -/
theorem sum_choose_smul (n k : ℕ) :
    ∑ ν ∈ range (n + 1), ν.choose k • bernsteinPolynomial R n ν = n.choose k • X ^ k := by
  rcases lt_or_ge n k with hnk | hkn
  · rw [Nat.choose_eq_zero_of_lt hnk, zero_smul]
    exact sum_eq_zero fun ν hν => by
      rw [Nat.choose_eq_zero_of_lt (by have := mem_range.mp hν; omega), zero_smul]
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hkn
  -- the terms with `ν < k` vanish; write `ν = k + i` and use `(X + (1 - X)) ^ l = 1`
  rw [add_assoc, sum_range_add, sum_eq_zero fun ν hν => by
    rw [Nat.choose_eq_zero_of_lt (mem_range.mp hν), zero_smul], zero_add]
  have h := add_pow (X : R[X]) (1 - X) l
  rw [add_sub_cancel, one_pow] at h
  rw [← mul_one (X ^ k), h, mul_sum, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hc : ((k + i).choose k * (k + l).choose (k + i) : R[X]) =
      (k + l).choose k * l.choose i := by
    have := Nat.choose_mul (n := k + l) (k := k + i) (s := k) (by omega)
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at this
    rw [mul_comm, ← Nat.cast_mul, ← Nat.cast_mul, this]
  rw [bernsteinPolynomial, Nat.add_sub_add_left, nsmul_eq_mul, nsmul_eq_mul, pow_add]
  linear_combination (X ^ k * X ^ i * (1 - X) ^ (l - i)) * hc

/-- The derivative of a Bernstein polynomial: `X (1 - X) b'ₙ,ᵥ = (ν - n X) bₙ,ᵥ`. -/
theorem X_mul_one_sub_X_mul_derivative (n ν : ℕ) :
    X * (1 - X) * derivative (bernsteinPolynomial R n ν) =
      (C (ν : R) - C (n : R) * X) * bernsteinPolynomial R n ν := by
  rcases lt_or_ge n ν with hnν | hνn
  · simp [eq_zero_of_lt R hnν]
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hνn
  rw [bernsteinPolynomial, Nat.add_sub_cancel_left, ← map_natCast C ((ν + l).choose ν),
    X_mul_one_sub_X_mul_derivative_C_mul_X_pow_mul_one_sub_X_pow, Nat.cast_add]

/-- **The three-term recurrence of the derivatives of a Bernstein polynomial**:
`X (1 - X) b⁽ᵏ⁺²⁾ = (ν - n X - (k + 1) (1 - 2X)) b⁽ᵏ⁺¹⁾ - (k + 1) (n - k) b⁽ᵏ⁾` for `b = bₙ,ᵥ`,
obtained by differentiating `X (1 - X) b' = (ν - n X) b`. -/
theorem X_mul_one_sub_X_mul_iterate_derivative_add_two (n ν k : ℕ) :
    X * (1 - X) * derivative^[k + 2] (bernsteinPolynomial R n ν) =
      ((ν : R[X]) - (n : R[X]) * X - ((k : R[X]) + 1) * (1 - 2 * X)) *
          derivative^[k + 1] (bernsteinPolynomial R n ν) -
        ((k : R[X]) + 1) * ((n : R[X]) - (k : R[X])) *
          derivative^[k] (bernsteinPolynomial R n ν) := by
  induction k with
  | zero =>
    have h := congrArg derivative (X_mul_one_sub_X_mul_derivative R n ν)
    simp only [derivative_mul, derivative_sub, derivative_natCast, derivative_X, derivative_one,
      map_natCast] at h
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Nat.cast_zero]
    linear_combination h
  | succ k ih =>
    have h := congrArg derivative ih
    simp only [derivative_mul, derivative_sub, derivative_add, derivative_natCast, derivative_X,
      derivative_one, derivative_ofNat, ← Function.iterate_succ_apply' (⇑derivative)] at h
    push_cast
    linear_combination h

/-- The derivative of a Bernstein sum is the Bernstein sum of one degree less of the forward
differences of its coefficients, times the degree:
`(∑_{ν ≤ n+1} c ν • bₙ₊₁,ν)' = (n + 1) • ∑_{ν ≤ n} (c (ν + 1) - c ν) • bₙ,ν`. -/
theorem derivative_sum_smul (n : ℕ) (c : ℕ → R) :
    derivative (∑ ν ∈ range (n + 2), c ν • bernsteinPolynomial R (n + 1) ν) =
      (n + 1) • ∑ ν ∈ range (n + 1), (c (ν + 1) - c ν) • bernsteinPolynomial R n ν := by
  simp only [derivative_sum, derivative_smul]
  -- split off `ν = 0` on the left, and `ν = n + 1`, where `bₙ,ₙ₊₁ = 0`, on the right
  rw [sum_range_succ', derivative_zero, Nat.cast_add_one]
  simp_rw [derivative_succ_aux, sub_smul, sum_sub_distrib]
  have hlast := sum_range_succ (fun ν => c ν • bernsteinPolynomial R n ν) (n + 1)
  rw [eq_zero_of_lt R (Nat.lt_succ_self n), smul_zero, add_zero] at hlast
  rw [← hlast, sum_range_succ' (fun ν => c ν • bernsteinPolynomial R n ν), Nat.add_sub_cancel]
  have key (a : R) (p : R[X]) : a • ((n + 1 : R[X]) * p) = (n + 1) • a • p := by
    rw [← mul_smul_comm, ← Nat.cast_add_one, ← nsmul_eq_mul]
  simp only [mul_sub, neg_mul, smul_sub, smul_neg, smul_add, sum_sub_distrib, smul_sum, key]
  abel

/-- The iterated derivatives of a Bernstein sum are Bernstein sums of the iterated forward
differences of its coefficients:
`(∑_{ν ≤ n} c ν • bₙ,ν)⁽ᵏ⁾ = n(n - 1)⋯(n - k + 1) ∑_{ν ≤ n - k} Δᵏc(ν) • bₙ₋ₖ,ᵥ`. Both sides vanish
for `k > n`. -/
theorem iterate_derivative_sum_smul (n k : ℕ) (c : ℕ → R) :
    derivative^[k] (∑ ν ∈ range (n + 1), c ν • bernsteinPolynomial R n ν) =
      n.descFactorial k •
        ∑ ν ∈ range (n - k + 1), Δ_[1]^[k] c ν • bernsteinPolynomial R (n - k) ν := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_smul, Nat.descFactorial_succ, mul_comm,
      mul_smul]
    rcases Nat.eq_zero_or_pos (n - k) with h | h
    · simp [h, bernsteinPolynomial]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt h
      rw [zero_add] at hm
      rw [hm, derivative_sum_smul, show n - (k + 1) = m by omega]
      simp only [Function.iterate_succ_apply', fwdDiff]

/-- The expansion of a Bernstein sum in powers of `X`: the coefficient of `Xᵏ` in
`∑_{ν ≤ n} c ν • bₙ,ν` is `C(n, k) Δᵏc(0)`. -/
theorem sum_smul_eq_sum_fwdDiff (n : ℕ) (c : ℕ → R) :
    ∑ ν ∈ range (n + 1), c ν • bernsteinPolynomial R n ν =
      ∑ k ∈ range (n + 1), (n.choose k • Δ_[1]^[k] c 0) • (X : R[X]) ^ k := by
  -- Newton's formula for the coefficients; its terms with `k > ν` vanish
  have hc : ∀ ν ∈ range (n + 1), c ν = ∑ k ∈ range (n + 1), ν.choose k • Δ_[1]^[k] c 0 := by
    intro ν hν
    have h := shift_eq_sum_fwdDiff_iter 1 c ν 0
    rw [zero_add, nsmul_eq_mul, mul_one, Nat.cast_id] at h
    refine h.trans (sum_subset (range_subset_range.2 (mem_range.1 hν)) fun k _ hk ↦ ?_)
    rw [Nat.choose_eq_zero_of_lt (by simpa using hk), zero_smul]
  calc ∑ ν ∈ range (n + 1), c ν • bernsteinPolynomial R n ν
      = ∑ ν ∈ range (n + 1), ∑ k ∈ range (n + 1),
          Δ_[1]^[k] c 0 • ν.choose k • bernsteinPolynomial R n ν := by
        refine sum_congr rfl fun ν hν ↦ ?_
        rw [hc ν hν, Finset.sum_smul]
        exact sum_congr rfl fun k _ ↦ by rw [smul_comm, smul_assoc]
    _ = ∑ k ∈ range (n + 1), (n.choose k • Δ_[1]^[k] c 0) • (X : R[X]) ^ k := by
        rw [sum_comm]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [← smul_sum, sum_choose_smul, smul_comm, smul_assoc]

/-- The Bernstein basis polynomials are nonnegative on `[0, 1]`. -/
theorem eval_nonneg {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R] (n ν : ℕ) {x : R}
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) : 0 ≤ (bernsteinPolynomial R n ν).eval x := by
  have : 0 ≤ 1 - x := sub_nonneg.2 hx₁
  simp only [bernsteinPolynomial, eval_mul, eval_pow, eval_natCast, eval_sub, eval_one, eval_X]
  positivity

/-- The Bernstein basis polynomials `bₙ,ᵥ`, `ν ≤ n`, are positive on `(0, 1)`. -/
theorem eval_pos {R : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R] {n ν : ℕ}
    (hν : ν ≤ n) {x : R} (hx₀ : 0 < x) (hx₁ : x < 1) :
    0 < (bernsteinPolynomial R n ν).eval x := by
  have : 0 < 1 - x := sub_pos.2 hx₁
  have := Nat.choose_pos hν
  simp only [bernsteinPolynomial, eval_mul, eval_pow, eval_natCast, eval_sub, eval_one, eval_X]
  positivity

end bernsteinPolynomial
