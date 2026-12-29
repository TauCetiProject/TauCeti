/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import TauCeti.RingTheory.Polynomial.Bernstein.Operator
import Mathlib.Tactic.LinearCombination

/-!
# Raising the degree of Bernstein polynomials

The Bernstein basis polynomials `bₙ,ₖ = C(n, k) Xᵏ (1 - X)ⁿ⁻ᵏ` satisfy the recurrence
`bₙ₊₁,ₖ₊₁ = X bₙ,ₖ + (1 - X) bₙ,ₖ₊₁`, and their products with `X` and `1 - X` are given by
`(n + 1) X bₙ,ₖ = (k + 1) bₙ₊₁,ₖ₊₁` and `(n + 1) (1 - X) bₙ,ₖ = (n + 1 - k) bₙ₊₁,ₖ`.

These relations give Averbach's formula for the difference of two consecutive Bernstein polynomials
of a function: `Bₙ f - Bₙ₊₁ f` is `X (1 - X) / (n (n + 1))` times the Bernstein sum of degree
`n - 1` of the second divided differences of `f` at the nodes
`k/n < (k + 1)/(n + 1) < (k + 1)/n`.

## Main statements

* `bernsteinPolynomial.succ_zero`, `bernsteinPolynomial.succ_succ`: the recurrence in the degree.
* `bernsteinPolynomial.succ_mul_succ_succ`, `bernsteinPolynomial.succ_sub_mul_succ`: the products of
  the basis polynomials with `X` and `1 - X`.
* `TauCeti.bernsteinPoly_sub_bernsteinPoly_succ`: Averbach's formula.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren 303, Springer, 1993,
  Chapter 10, Theorem 4.1, p. 309, proof p. 310.
-/

public section

open Polynomial Finset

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

end bernsteinPolynomial

namespace TauCeti

variable {K : Type*} [Field K] [CharZero K]

/-- The second divided difference in Averbach's formula, times `1 / (n (n + 1))`, as a combination
of values of `f`, for `n = k + j + 1`. -/
private theorem averbach_dividedDifference (f : K → K) {n k j : ℕ} (hn : k + j + 1 = n) :
    1 / ((n : K) * (n + 1)) *
        ((slope f ((k + 1) / (n + 1)) ((k + 1) / n) - slope f (k / n) ((k + 1) / (n + 1))) /
          ((k + 1) / n - k / n)) =
      (f ((k + 1) / n) - f ((k + 1) / (n + 1))) * (n / (k + 1)) +
        (f (k / n) - f ((k + 1) / (n + 1))) * (n / (j + 1)) := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hn1 : (n + 1 : K) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hk0 : (k + 1 : K) ≠ 0 := Nat.cast_add_one_ne_zero k
  have hj0 : (j + 1 : K) ≠ 0 := Nat.cast_add_one_ne_zero j
  have hnj : (n : K) = k + j + 1 := by rw [← hn]; push_cast; rfl
  have d1 : (k + 1) / n - (k + 1) / (n + 1) = (k + 1) / ((n : K) * (n + 1)) := by
    field_simp; ring
  have d2 : (k + 1) / (n + 1) - k / n = (j + 1) / ((n : K) * (n + 1)) := by
    rw [div_sub_div _ _ hn1 hn0, mul_comm (n + 1 : K) n]
    congr 1
    rw [hnj]; ring
  rw [slope_def_field, slope_def_field, d1, d2, ← sub_div, add_sub_cancel_left]
  field_simp
  ring

/-- The `k`-th summand of Averbach's formula in the Bernstein bases of degrees `n` and `n + 1`. -/
private theorem averbach_summand (f : K → K) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    C (1 / ((n : K) * (n + 1))) * X * (1 - X) *
        (C ((slope f ((k + 1) / (n + 1)) ((k + 1) / n) - slope f (k / n) ((k + 1) / (n + 1))) /
          ((k + 1) / n - k / n)) * bernsteinPolynomial K (n - 1) k) =
      (1 - X) * (C (f ((k + 1) / n)) * bernsteinPolynomial K n (k + 1)) +
        X * (C (f (k / n)) * bernsteinPolynomial K n k) -
        C (f ((k + 1) / (n + 1))) * bernsteinPolynomial K (n + 1) (k + 1) := by
  rw [bernsteinPolynomial.succ_succ]
  rcases le_or_gt n k with hk | hk
  · -- For `k > n` all terms vanish, and for `k = n` the two values of `f` are both `f 1`.
    rw [bernsteinPolynomial.eq_zero_of_lt K (by omega : n - 1 < k),
      bernsteinPolynomial.eq_zero_of_lt K (Nat.lt_succ_of_le hk)]
    rcases hk.eq_or_lt with rfl | hk
    · rw [div_self (Nat.cast_add_one_ne_zero n),
        div_self (Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hn))]
      ring
    · rw [bernsteinPolynomial.eq_zero_of_lt K hk]
      ring
  obtain ⟨j, hj⟩ : ∃ j, k + j + 1 = n := ⟨n - 1 - k, by omega⟩
  have hk0 : (k + 1 : K) ≠ 0 := Nat.cast_add_one_ne_zero k
  have hj0 : (j + 1 : K) ≠ 0 := Nat.cast_add_one_ne_zero j
  -- The basis polynomials of degree `n` as multiples of the one of degree `n - 1`.
  have e1 : bernsteinPolynomial K n (k + 1) =
      C ((n : K) / (k + 1)) * X * bernsteinPolynomial K (n - 1) k := by
    have h := bernsteinPolynomial.succ_mul_succ_succ K (n - 1) k
    rw [Nat.sub_add_cancel hn, ← C_eq_natCast, ← C_eq_natCast, Nat.cast_add_one] at h
    refine mul_left_cancel₀ (C_ne_zero.2 hk0) (h.trans ?_)
    rw [← mul_assoc, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ hk0]
  have e2 : bernsteinPolynomial K n k =
      C ((n : K) / (j + 1)) * (1 - X) * bernsteinPolynomial K (n - 1) k := by
    have h := bernsteinPolynomial.succ_sub_mul_succ K (n - 1) k
    rw [Nat.sub_add_cancel hn, (by omega : n - k = j + 1), ← C_eq_natCast, ← C_eq_natCast,
      Nat.cast_add_one] at h
    refine mul_left_cancel₀ (C_ne_zero.2 hj0) (h.trans ?_)
    rw [← mul_assoc, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ hj0]
  have e3 := congrArg C (averbach_dividedDifference f hj)
  rw [e1, e2]
  simp only [C_mul, C_add, C_sub] at e3 ⊢
  linear_combination X * (1 - X) * bernsteinPolynomial K (n - 1) k * e3

/-- **Averbach's formula**: for `n ≥ 1`, the difference `Bₙ f - Bₙ₊₁ f` of consecutive Bernstein
polynomials is `X (1 - X) / (n (n + 1)) ∑_{k < n} f[k/n, (k + 1)/(n + 1), (k + 1)/n] bₙ₋₁,ₖ`, where
`f[a, b, c] = (slope f b c - slope f a b) / (c - a)` is the second divided difference. -/
theorem bernsteinPoly_sub_bernsteinPoly_succ {n : ℕ} (hn : 1 ≤ n) (f : K → K) :
    bernsteinPoly n f - bernsteinPoly (n + 1) f =
      C (1 / ((n : K) * (n + 1))) * X * (1 - X) *
        ∑ k ∈ range n,
          C ((slope f ((k + 1) / (n + 1)) ((k + 1) / n) - slope f (k / n) ((k + 1) / (n + 1))) /
              ((k + 1) / n - k / n)) * bernsteinPolynomial K (n - 1) k := by
  rw [mul_sum, sum_congr rfl fun k _ ↦ averbach_summand f hn k]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]
  -- Each of the three sums is a Bernstein polynomial without its terms at `0` or `1`.
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hn1 : (n + 1 : K) ≠ 0 := Nat.cast_add_one_ne_zero n
  have h1 := bernsteinPoly_def n f
  have h2 := bernsteinPoly_def n f
  have h3 := bernsteinPoly_def (n + 1) f
  rw [sum_range_succ'] at h1
  rw [sum_range_succ] at h2
  rw [sum_range_succ', sum_range_succ] at h3
  simp only [bernsteinPolynomial.succ_succ K n n, bernsteinPolynomial.succ_zero,
    bernsteinPolynomial.eq_zero_of_lt K (Nat.lt_succ_self n), Nat.cast_add_one, div_self hn0,
    div_self hn1, Nat.cast_zero, zero_div] at h1 h2 h3
  linear_combination (1 - X) * h1 + X * h2 - h3

end TauCeti
