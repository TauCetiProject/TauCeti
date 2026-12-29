/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Bernstein.Basic
-- Proof-only: sums divided by a scalar, evaluation of scalar multiples, `field_simp` and
-- `linear_combination`.
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Central moments of the Bernstein basis

The central moments of the Bernstein basis `bₙ,ₖ = bernsteinPolynomial R n k` are the polynomials
`Tₙ,ₛ = ∑_{k ≤ n} (k - n X)ˢ bₙ,ₖ`. On `[0, 1]`, `Tₙ,ₛ(x)` is the `s`-th central moment of a
binomial distribution with parameters `n` and `x`. They satisfy `Tₙ,₀ = 1`, `Tₙ,₁ = 0` and the
recurrence `Tₙ,ₛ₊₂ = X (1 - X) (T'ₙ,ₛ₊₁ + n (s + 1) Tₙ,ₛ)`, which follows from
`X (1 - X) b'ₙ,ₖ = (k - n X) bₙ,ₖ`. By induction on `s`, `Tₙ,ₛ` is a polynomial in `n` of degree
at most `⌊s/2⌋` whose coefficients are polynomials in `X` that do not depend on `n`. Except
for the statements about the nodes `k / n`, which need a field, everything here holds over any
commutative ring; the resulting bound `|Tₙ,ₛ(x)| ≤ Aₛ n^⌊s/2⌋` on `[0, 1]` is
in `TauCeti/Analysis/Approximation/PositiveOperators/Bernstein/CentralMoment.lean`.

## Main definitions

* `TauCeti.bernsteinCentralMoment R n s`: the polynomial `Tₙ,ₛ = ∑_{k ≤ n} (k - n X)ˢ bₙ,ₖ`.

## Main statements

* `TauCeti.eval_bernsteinCentralMoment`: `Tₙ,ₛ(x) = ∑_{k ≤ n} (k - n x)ˢ bₙ,ₖ(x)`.
* `TauCeti.map_bernsteinCentralMoment`: `Tₙ,ₛ` commutes with ring homomorphisms.
* `TauCeti.bernsteinCentralMoment_add_two`: `Tₙ,ₛ₊₂ = X (1 - X) (T'ₙ,ₛ₊₁ + n (s + 1) Tₙ,ₛ)`.
* `TauCeti.bernsteinCentralMoment_two`: `Tₙ,₂ = n X (1 - X)`.
* `TauCeti.bernsteinCentralMoment_three`, `TauCeti.bernsteinCentralMoment_four`:
  `Tₙ,₃ = n X (1 - X) (1 - 2X)` and `Tₙ,₄ = 3 n² (X (1 - X))² + n X (1 - X) (1 - 6 X (1 - X))`.
* `TauCeti.exists_bernsteinCentralMoment_eq_sum`: `Tₙ,ₛ = ∑_{j ≤ ⌊s/2⌋} nʲ Pₛ,ⱼ` with polynomials
  `Pₛ,ⱼ` independent of `n`.
* `TauCeti.sum_div_sub_pow_mul_eval_bernsteinPolynomial`: over a field,
  `∑_{k ≤ n} (k / n - x)ˢ bₙ,ₖ(x) = Tₙ,ₛ(x) / nˢ`.
* `TauCeti.eval_sum_smul_bernsteinPolynomial_quadratic`: the Bernstein polynomials of a quadratic
  centred at `x`, evaluated at `x`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren 303, Springer, 1993,
  Chapter 10, §1, Theorem 1.1, pp. 303-304, (1.5), p. 304, and (2.1), p. 305.
-/

public section

noncomputable section

open Polynomial Finset

namespace TauCeti

variable (R : Type*) [CommRing R]

/-- The central moments `Tₙ,ₛ = ∑_{k ≤ n} (k - n X)ˢ bₙ,ₖ` of the Bernstein basis
`bₙ,ₖ = bernsteinPolynomial R n k`. -/
def bernsteinCentralMoment (n s : ℕ) : R[X] :=
  ∑ k ∈ range (n + 1), (C (k : R) - C (n : R) * X) ^ s * bernsteinPolynomial R n k

theorem bernsteinCentralMoment_def (n s : ℕ) :
    bernsteinCentralMoment R n s =
      ∑ k ∈ range (n + 1), (C (k : R) - C (n : R) * X) ^ s * bernsteinPolynomial R n k := (rfl)

/-- The value of `Tₙ,ₛ` at `x` is `∑_{k ≤ n} (k - n x)ˢ bₙ,ₖ(x)`. -/
theorem eval_bernsteinCentralMoment (n s : ℕ) (x : R) :
    (bernsteinCentralMoment R n s).eval x =
      ∑ k ∈ range (n + 1), ((k : R) - n * x) ^ s * (bernsteinPolynomial R n k).eval x := by
  simp [bernsteinCentralMoment_def, eval_finsetSum]

/-- The central moments are compatible with ring homomorphisms. -/
@[simp]
theorem map_bernsteinCentralMoment {S : Type*} [CommRing S] (f : R →+* S) (n s : ℕ) :
    (bernsteinCentralMoment R n s).map f = bernsteinCentralMoment S n s := by
  simp [bernsteinCentralMoment_def, Polynomial.map_sum, bernsteinPolynomial.map]

/-- `Tₙ,₀ = 1`: the Bernstein basis is a partition of unity. -/
@[simp]
theorem bernsteinCentralMoment_zero_right (n : ℕ) : bernsteinCentralMoment R n 0 = 1 := by
  simp only [bernsteinCentralMoment_def, pow_zero, one_mul, bernsteinPolynomial.sum]

/-- `Tₙ,₁ = 0`: the Bernstein basis has mean `n X`. -/
@[simp]
theorem bernsteinCentralMoment_one_right (n : ℕ) : bernsteinCentralMoment R n 1 = 0 := by
  simp only [bernsteinCentralMoment_def, pow_one, sub_mul, sum_sub_distrib, ← mul_sum,
    bernsteinPolynomial.sum, mul_one, map_natCast, ← nsmul_eq_mul, bernsteinPolynomial.sum_smul,
    sub_self]

/-- `T₀,ₛ = 0ˢ`. -/
@[simp]
theorem bernsteinCentralMoment_zero_left (s : ℕ) : bernsteinCentralMoment R 0 s = 0 ^ s := by
  simp [bernsteinCentralMoment_def, bernsteinPolynomial]

/-- **The recurrence of the central moments**:
`Tₙ,ₛ₊₂ = X (1 - X) (T'ₙ,ₛ₊₁ + n (s + 1) Tₙ,ₛ)`. -/
theorem bernsteinCentralMoment_add_two (n s : ℕ) :
    bernsteinCentralMoment R n (s + 2) = X * (1 - X) *
      (derivative (bernsteinCentralMoment R n (s + 1)) +
        C ((n : R) * (s + 1)) * bernsteinCentralMoment R n s) := by
  simp only [bernsteinCentralMoment_def, derivative_sum, mul_sum, ← sum_add_distrib, mul_add]
  refine sum_congr rfl fun k _ ↦ ?_
  have h := bernsteinPolynomial.X_mul_one_sub_X_mul_derivative R n k
  simp only [derivative_mul, derivative_pow, derivative_sub, derivative_natCast, derivative_X,
    zero_sub, zero_mul, zero_add, mul_one, map_mul, map_add, map_natCast, map_one, Nat.cast_add,
    Nat.cast_one, Nat.add_sub_cancel] at h ⊢
  linear_combination (-((k : R[X]) - (n : R[X]) * X) ^ (s + 1)) * h

/-- `Tₙ,₂ = n X (1 - X)`: the variance of the Bernstein basis. -/
@[simp]
theorem bernsteinCentralMoment_two (n : ℕ) :
    bernsteinCentralMoment R n 2 = (n : R[X]) * X * (1 - X) := by
  simpa only [bernsteinCentralMoment_def, map_natCast, nsmul_eq_mul,
    sub_sq_comm ((n : R[X]) * X)] using bernsteinPolynomial.variance R n

/-- `Tₙ,₃ = n X (1 - X) (1 - 2X)`: the third central moment of the Bernstein basis. -/
@[simp]
theorem bernsteinCentralMoment_three (n : ℕ) :
    bernsteinCentralMoment R n 3 = (n : R[X]) * X * (1 - X) * (1 - 2 * X) := by
  rw [bernsteinCentralMoment_add_two, bernsteinCentralMoment_two, bernsteinCentralMoment_one_right]
  simp only [derivative_mul, derivative_natCast, derivative_X, derivative_sub, derivative_one]
  ring

/-- `Tₙ,₄ = 3 n² (X (1 - X))² + n X (1 - X) (1 - 6 X (1 - X))`: the fourth central moment of the
Bernstein basis. -/
@[simp]
theorem bernsteinCentralMoment_four (n : ℕ) :
    bernsteinCentralMoment R n 4 = 3 * (n : R[X]) ^ 2 * (X * (1 - X)) ^ 2 +
      (n : R[X]) * X * (1 - X) * (1 - 6 * (X * (1 - X))) := by
  rw [bernsteinCentralMoment_add_two, bernsteinCentralMoment_three, bernsteinCentralMoment_two]
  simp only [derivative_mul, derivative_natCast, derivative_X, derivative_sub, derivative_one,
    derivative_ofNat, map_mul, map_add, map_natCast, map_one, map_ofNat, Nat.cast_ofNat]
  ring

/-- `Tₙ,ₛ` is a polynomial in `n` of degree at most `⌊s/2⌋` whose coefficients `Pₛ,ⱼ` are
polynomials in `X` that do not depend on `n`: `Tₙ,ₛ = ∑_{j ≤ ⌊s/2⌋} nʲ Pₛ,ⱼ`, with `Pₛ,ⱼ = 0` for
`j > ⌊s/2⌋`. -/
theorem exists_bernsteinCentralMoment_eq_sum (s : ℕ) :
    ∃ P : ℕ → R[X], (∀ j, s / 2 < j → P j = 0) ∧
      ∀ n : ℕ, bernsteinCentralMoment R n s = ∑ j ∈ range (s / 2 + 1), C ((n : R) ^ j) * P j := by
  induction s using Nat.twoStepInduction with
  | zero =>
    exact ⟨fun j ↦ if j = 0 then 1 else 0, fun j hj ↦ ite_eq_right (by omega), fun n ↦ by simp⟩
  | one => exact ⟨0, fun _ _ ↦ rfl, fun n ↦ by simp⟩
  | more s ih₀ ih₁ =>
    obtain ⟨P₀, hP₀, hT₀⟩ := ih₀
    obtain ⟨P₁, hP₁, hT₁⟩ := ih₁
    refine ⟨fun j ↦ X * (1 - X) * (derivative (P₁ j) +
      C ((s : R) + 1) * if j = 0 then 0 else P₀ (j - 1)), fun j hj ↦ ?_, fun n ↦ ?_⟩
    · simp [hP₁ j (by omega), hP₀ (j - 1) (by omega)]
    -- The `P₁`-part: extend the range of the sum by the vanishing terms.
    have h₁ : ∑ j ∈ range (s / 2 + 2), C ((n : R) ^ j) * derivative (P₁ j) =
        derivative (bernsteinCentralMoment R n (s + 1)) := by
      rw [hT₁ n, derivative_sum]
      refine (sum_subset (range_subset_range.2 (by omega)) fun j hj hj' ↦ ?_).symm.trans
        (sum_congr rfl fun j _ ↦ (derivative_C_mul _ _).symm)
      rw [mem_range] at hj hj'
      simp [hP₁ j (by omega)]
    -- The `P₀`-part: shift the index by one.
    have h₀ : ∑ j ∈ range (s / 2 + 2),
        C ((n : R) ^ j) * (C ((s : R) + 1) * if j = 0 then 0 else P₀ (j - 1)) =
          C ((n : R) * (s + 1)) * bernsteinCentralMoment R n s := by
      rw [sum_range_succ', hT₀ n, mul_sum]
      simp only [Nat.succ_ne_zero, ↓reduceIte, mul_zero, add_zero, Nat.add_sub_cancel, pow_succ,
        map_mul]
      exact sum_congr rfl fun j _ ↦ by ring
    rw [bernsteinCentralMoment_add_two, show (s + 2) / 2 + 1 = s / 2 + 2 by omega, ← h₁, ← h₀,
      ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring

section Field

variable {K : Type*} [Field K] {n : ℕ}

/-- The central moments of the nodes `k / n` themselves:
`∑_{k ≤ n} (k / n - x)ˢ bₙ,ₖ(x) = Tₙ,ₛ(x) / nˢ`. -/
theorem sum_div_sub_pow_mul_eval_bernsteinPolynomial (hn : (n : K) ≠ 0) (s : ℕ) (x : K) :
    ∑ k ∈ range (n + 1), ((k : K) / n - x) ^ s * (bernsteinPolynomial K n k).eval x =
      (bernsteinCentralMoment K n s).eval x / (n : K) ^ s := by
  rw [eval_bernsteinCentralMoment, sum_div]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [div_sub' hn, div_pow, div_mul_eq_mul_div]

/-- The Bernstein polynomial of degree `n` of the quadratic `t ↦ a + b (t - x) + c (t - x)²` has
the value `a + c x (1 - x) / n` at `x`: the affine part is reproduced, and the quadratic part
contributes the variance. -/
theorem eval_sum_smul_bernsteinPolynomial_quadratic (hn : (n : K) ≠ 0) (a b c x : K) :
    (∑ k ∈ range (n + 1), (a + b * (k / n - x) + c * (k / n - x) ^ 2) •
      bernsteinPolynomial K n k).eval x = a + c * (x * (1 - x) / n) := by
  have h₀ := sum_div_sub_pow_mul_eval_bernsteinPolynomial hn 0 x
  have h₁ := sum_div_sub_pow_mul_eval_bernsteinPolynomial hn 1 x
  have h₂ := sum_div_sub_pow_mul_eval_bernsteinPolynomial hn 2 x
  simp only [pow_zero, one_mul, pow_one, bernsteinCentralMoment_zero_right,
    bernsteinCentralMoment_one_right, bernsteinCentralMoment_two, eval_one, eval_zero, eval_mul,
    eval_sub, eval_X, eval_natCast, zero_div, div_one] at h₀ h₁ h₂
  simp only [eval_finsetSum, eval_smul, smul_eq_mul, add_mul, mul_assoc, sum_add_distrib,
    ← mul_sum, h₀, h₁, h₂]
  field_simp
  ring

end Field

end TauCeti
