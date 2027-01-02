/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Smeval
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Combinatorics.Enumerative.Stirling
public import TauCeti.Combinatorics.Enumerative.Lah
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Algebra.Group.BackwardDiff
public import TauCeti.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Parity
import TauCeti.Algebra.Polynomial.Sequence
import TauCeti.Algebra.Ring.Commutator
import TauCeti.Data.Nat.Factorial.NatCast

/-!
# Pochhammer polynomials

This module provides basic lemmas for descending Pochhammer polynomials `descPochhammer R n`
over general rings, together with their sums over integer intervals and their forward
differences, evaluation identities for ascending Pochhammer polynomials `ascPochhammer R n`
over general rings together with their backward differences, the Chu–Vandermonde identity over
commutative rings, and the nonvanishing of ascending Pochhammer polynomials off the nonpositive
integers.

For `descPochhammer`, monicity holds over any ring and the degree results require a nontrivial ring.
The summation identity also holds over arbitrary rings; no division by `m + 1` is needed.
The Lah numbers `Nat.lah` express the ascending Pochhammer polynomials in the descending ones
and, with alternating signs, the descending ones in the ascending ones, over every ring.

## Main declarations

* `TauCeti.monic_descPochhammer`: `descPochhammer R n` is monic over any ring `R`.
* `TauCeti.descPochhammer_natDegree`: `(descPochhammer R n).natDegree = n` for nontrivial `R`.
* `TauCeti.descPochhammer_degree`: `(descPochhammer R n).degree = n` for nontrivial `R`.
* `TauCeti.descPochhammer_eq_prod_range`: over a commutative ring, `descPochhammer R n` is the
  product of the linear factors `X - j` for `j < n`.
* `TauCeti.descPochhammer_succ_eval_add_one`: the falling factorial of degree `m + 1` at `x + 1` is
  `x + 1` times the one of degree `m` at `x`.
* `TauCeti.mul_descPochhammer_eval`: `x` times the falling factorial of degree `j` at `x` is the
  one of degree `j + 1` plus `j` times the one of degree `j`.
* `TauCeti.pow_mul_pow_eq_descPochhammer_eval`: if `b a = a b + 1`, then `aⁿ bⁿ` is the falling
  factorial of degree `n` at `a b`.
* `TauCeti.descPochhammer_succ_smeval_of_sq_eq_zero`: at a square-zero element `ε`, the falling
  factorial of degree `n + 1` is `(-1) ^ n n! ε`.
* `TauCeti.factorial_dvd_descPochhammer_eval`: the values of the falling factorial of degree `n`
  at the integers are divisible by `n!`.
* `TauCeti.sum_Ico_descPochhammer_eval`: its sum over a half-open integer interval is the endpoint
  difference of the next falling factorial, after clearing the denominator.
* `TauCeti.mul_prod_sq_sub_sq_eq_descPochhammer_eval`: the odd polynomial
  `x (x² - 1²) ⋯ (x² - k²)` is the falling factorial of degree `2k + 1` at `x + k`.
* `TauCeti.factorial_dvd_mul_prod_sq_sub_sq`: its values at the integers are divisible by
  `(2k + 1)!`.
* `TauCeti.two_mul_prod_sq_sub_sq_eq`: twice the even polynomial `(x² - 0²) ⋯ (x² - k²)` is the
  sum of the falling factorials of degree `2k + 2` at `x + k + 1` and at `x + k`.
* `TauCeti.mul_factorial_dvd_prod_sq_sub_sq`: its values at the integers are divisible by
  `(k + 1) (2k + 1)! = (2k + 2)! / 2`, which is its value at `k + 1`
  (`TauCeti.prod_sq_sub_sq_eq_mul_factorial`).
* `TauCeti.prod_sub_mul_add_add_one_eq_descPochhammer_eval`: the polynomial
  `∏_{m < k} (x - m) (x + m + 1)` in `x (x + 1)` is the falling factorial of degree `2k` at `x + k`.
* `TauCeti.two_mul_add_one_mul_prod_sub_mul_add_add_one_eq`: weighted by `2x + 1`, it is the sum
  of the falling factorials of degree `2k + 1` at `x + k + 1` and at `x + k`.
* `TauCeti.factorial_dvd_two_mul_add_one_mul_prod_sub_mul_add_add_one`: the values of the weighted
  polynomial at the integers are divisible by `(2k + 1)!`.
* `TauCeti.fwdDiff_descPochhammer_succ_eval`: the forward difference of the falling factorial of
  degree `n + 1` is `n + 1` times the one of degree `n`.
* `TauCeti.fwdDiff_iter_descPochhammer_eval`: the `k`-th forward difference of the falling
  factorial of degree `j` is `j (j - 1) ⋯ (j - k + 1)` times the falling factorial of degree
  `j - k`.
* `TauCeti.bwdDiff_ascPochhammer_succ_eval`: the backward difference of the rising factorial of
  degree `n + 1` is `n + 1` times the one of degree `n`.
* `TauCeti.bwdDiff_ascPochhammer_mul_ascPochhammer_div_factorial`: the backward difference in `x`
  of `(x)ₙ₊₁ (y)ₙ₊₁ / (n + 1)!` is `y (x)ₙ (y + 1)ₙ / n!`.
* `TauCeti.bwdDiff_iter_ascPochhammer_eval`: the `k`-th backward difference of the rising
  factorial of degree `j` is `j (j - 1) ⋯ (j - k + 1)` times the rising factorial of degree
  `j - k`.
* `TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval`: in any ring, `x ^ m` is
  the sum of the falling factorials of degree `j` at `x` weighted by the Stirling numbers of the
  second kind `S(m, j)`.
* `RingHom.map_ascPochhammer_eval` shows that ring homomorphisms preserve rising factorials.
* `TauCeti.isMonicOfDegree_C_neg_one_pow_mul_ascPochhammer_eval_C_sub_X` shows that
  `(−1)ⁿ (y − X)ₙ` is monic of degree `n` over a nontrivial ring.
* `TauCeti.natDegree_ascPochhammer_eval_C_sub_X` computes the degree of `(y − X)ₙ`.
* `TauCeti.coeff_mul_ascPochhammer_eval_C_sub_X` computes the coefficient of degree `m + n`
  in `p (y − X)ₙ` when `p` has degree at most `m`.
* `TauCeti.mul_ascPochhammer_eval_half_add_one` simplifies the very-well-poised factor
  `a (a/2 + 1)ₖ (a/2 + k)ₙ₋ₖ` to `(a/2)ₙ (a + 2k)` for `k ≤ n`.
* `TauCeti.ascPochhammer_add_eval`: `(x)ₖ₊ₘ = (x)ₖ (x + k)ₘ`, with its form
  `TauCeti.ascPochhammer_eval_eq_mul_of_le`: `(x)ₙ = (x)ₖ (x + k)ₙ₋ₖ` for `k ≤ n`, and
  `TauCeti.ascPochhammer_eval_add_eq_mul_of_le`: `(x + j)ₙ₋ⱼ = (x + j)ₖ₋ⱼ (x + k)ₙ₋ₖ` for
  `j ≤ k ≤ n`,
  `TauCeti.ascPochhammer_eval_ne_zero_of_le`: `(x)ₙ ≠ 0` implies `(x)ₖ ≠ 0` for `k ≤ n`,
  `TauCeti.ascPochhammer_eval_add_ne_zero_of_add_le`: it implies `(x + i)ₖ ≠ 0` for `i + k ≤ n`, and
  `TauCeti.ascPochhammer_succ_eval_left`: `(x)ₙ₊₁ = x (x + 1)ₙ`.
* `TauCeti.ascPochhammer_eq_prod_range`: `ascPochhammer R n` is the product of the linear factors
  `X + j` for `j < n`.
* `TauCeti.ascPochhammer_eval_eq_prod_range`: `(x)ₙ = x (x + 1) ⋯ (x + n - 1)` as a product over
  `Finset.range n`.
* `TauCeti.ascPochhammer_eval_nonneg`: `0 ≤ (x)ₙ` for `x ≥ 0` in an ordered semiring.
* `TauCeti.abs_descPochhammer_eval_neg`: `|(−x)^(n↓)| = x^(n↑)` for `x ≥ 0` in a linearly ordered
  ring.
* `TauCeti.descPochhammer_eval_neg`: `(−r)^(n↓) = (−1)ⁿ r^(n↑)`, with its value
  `TauCeti.descPochhammer_eval_neg_one`: `(−1)(−2)⋯(−n) = (−1)ⁿ n!`, and
  `TauCeti.abs_descPochhammer_eval_neg_one`: the absolute value `n!` in a linearly ordered ring.
* `TauCeti.ascPochhammer_eval_neg_natCast`: `(−n)ₖ = (−1)ᵏ k! C(n, k)`, and
  `TauCeti.ascPochhammer_eval_neg_natCast_ne_zero`: in characteristic zero, it does not vanish
  for `k ≤ n`.
* `TauCeti.ascPochhammer_eval_neg_sub_add_one`: `(−b − k + 1)ₖ = (−1)ᵏ (b)ₖ`, and
  `TauCeti.ascPochhammer_eval_one_sub_sub_add`: its shifted form
  `(1 − x − n + j)ₙ₋ⱼ = (−1)ⁿ⁻ʲ (x)ₙ₋ⱼ`.
* `TauCeti.ascPochhammer_eval_two_mul`: the duplication formula
  `(2x)₂ₖ = 4ᵏ (x)ₖ (x + 1/2)ₖ`.
* `TauCeti.ascPochhammer_eval_mul_ascPochhammer_eval_one_sub_sub`: the reflection
  `(x)ⱼ (1 − m − x)ₘ₋ⱼ = (−1)^{m−j} (x)ₘ` for `j ≤ m`.
* `List.prod_map_ascPochhammer_eval_mul_prod_map_ascPochhammer_eval_one_sub_sub`: the same
  reflection multiplied over a list of parameters in a commutative ring.
* `TauCeti.sum_range_succ_ascPochhammer_mul_pow`: the sums
  `Sₙ = ∑_{k<n} (a + k + 1)_{n−k−1} zᵏ` satisfy `S_{n+1} = (a + n) Sₙ + zⁿ`.
* `TauCeti.ascPochhammer_eval_sub_natCast_add_add_one`: the reindexing
  `(a − n + k + 1)_{n−k−1} = (a − (n − 1 − k))_{n−1−k}`.
* `Nat.sum_choose_mul_descPochhammer_eval_div`: Chu–Vandermonde with falling factorials.
* `TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer`: the Chu–Vandermonde identity
  `∑ₖ (−1)ᵏ C(n, k) (b)ₖ (c + k)ₙ₋ₖ = (c − b)ₙ`, from Mathlib's `Ring.descPochhammer_smeval_add`.
* `TauCeti.ascPochhammer_eval_neg_div`: over a field of characteristic zero, the expansion
  `(−x)ₖ / (−N)ₖ = ∑ⱼ (−1)ʲ C(k, j) (x − N)ⱼ / (−N)ⱼ` for natural numbers `k ≤ N`.
* `TauCeti.ascPochhammer_eval_ne_zero`: over a domain, the rising factorial `(c)ₖ` does not
  vanish when `c` is not a nonpositive integer, and
  `TauCeti.ascPochhammer_eval_one_sub_ne_zero`: `(1 − x)ₖ` does not vanish when `x ∉ {1, …, k}`.
* `TauCeti.linearIndependent_descPochhammer`: the polynomials `descPochhammer R n` are linearly
  independent over any ring, and `TauCeti.sum_C_mul_descPochhammer_sub_eq_iff`: the coefficients
  `r k` of an expansion `∑_{k ≤ m} r k (x)_{m-k}` in falling factorials are unique.
* `TauCeti.linearIndependent_ascPochhammer`: the polynomials `ascPochhammer R n` are linearly
  independent, and `TauCeti.eventually_sum_mul_ascPochhammer_eval_ne_zero_cofinite`: over a
  commutative ring without zero divisors, a nontrivial combination `∑ᵢ βᵢ (x)ᵢ` is nonzero for all
  but finitely many `x`.
* `TauCeti.descPochhammer_eval_ne_zero`: over a domain, the falling factorial does not vanish at
  a point that is not a natural number.
* `TauCeti.exists_forall_descPochhammer_mul_of_eventually`: a relation `P(k) f(k) = Q(k) g(k)`
  holding for large `k : ℕ` holds for every `k` after multiplying `P` and `Q` by a falling
  factorial polynomial.
* `TauCeti.sum_choose_mul_descPochhammer_eval`: the Chu–Vandermonde identity
  `∑_{j ≤ n} C(n, j) u^{(j)} v^{(n - j)} = (u + v)^{(n)}` for falling factorials of commuting
  `u` and `v`.
* `TauCeti.sum_choose_mul_ascPochhammer_eval`: the finite form `∑ⱼ C(n, j) (u)ⱼ (v)ₙ₋ⱼ = (u + v)ₙ`
  for commuting elements `u`, `v` of a ring.
* `Nat.choose_succ_mul_descPochhammer_succ_eval`: the recurrence
  `C(n, k + 1) x^{(k + 1)} (k + 1) = C(n, k) x^{(k)} (n - k) (x - k)` of `C(n, k) x^{(k)}` in `k`,
  for the falling factorials `x^{(k)}`.
* `TauCeti.ascPochhammer_eval_neg_mul_ascPochhammer_eval`,
  `TauCeti.ascPochhammer_eval_neg_mul_ascPochhammer_eval_add_two`: the products
  `(−a)ₖ (a)ₖ = (−1)ᵏ ∏_{l<k} (a² − l²)` and `(−a)ₖ (a + 2)ₖ = (−1)ᵏ ∏_{l<k} ((a + 1)² − (l + 1)²)`.
* `TauCeti.ascPochhammer_two_mul_eval_sub_natCast_add_one`: `(a − k + 1)₂ₖ = (−1)ᵏ (−a)ₖ (a + 1)ₖ`
  over any ring, the polynomial form of `Γ(a + k + 1) / Γ(a − k + 1)`.
* `TauCeti.two_pow_mul_ascPochhammer_eval_div_two`: `2ᵏ (b/2)ₖ = ∏_{l<k} (2l + b)`.
* `TauCeti.prod_range_sub_two_mul`: `∏_{r<k} (x − 2r) = (−2)ᵏ (−x/2)ₖ`.
* `TauCeti.prod_range_sq_sub_sq_eq_ascPochhammer_eval_mul`:
  `∏_{l<k} ((x + 2l + 1)² − y²) = 4ᵏ ((x − y + 1)/2)ₖ ((x + y + 1)/2)ₖ`.
* `TauCeti.ascPochhammer_eq_sum_lah`, `TauCeti.ascPochhammer_eval_eq_sum_lah`:
  `(x)ₙ = ∑_{k ≤ n} L(n, k) [x]ₖ` in `R[X]` and in `R`, for every ring `R`.
* `TauCeti.descPochhammer_eq_sum_lah`, `TauCeti.descPochhammer_eval_eq_sum_lah`:
  `[x]ₙ = ∑_{k ≤ n} (-1)^(n - k) L(n, k) (x)ₖ` in `R[X]` and in `R`, for every ring `R`.

## References

* [NIST Digital Library of Mathematical Functions, 5.2.9](https://dlmf.nist.gov/5.2.E9)
-/

public section

/-- A ring homomorphism sends the rising factorial of `x` to that of its image. -/
theorem RingHom.map_ascPochhammer_eval {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (n : ℕ) (x : R) :
    f ((ascPochhammer R n).eval x) = (ascPochhammer S n).eval (f x) := by
  rw [← ascPochhammer_map f, Polynomial.eval_map_apply]

namespace TauCeti

open Polynomial

/-- The descending Pochhammer polynomial is monic over any ring. Unlike
`_root_.monic_descPochhammer`, this needs neither `[Nontrivial R]` nor `[NoZeroDivisors R]`. -/
theorem monic_descPochhammer {R : Type*} [Ring R] (n : ℕ) :
    Monic (descPochhammer R n) := by
  rw [← descPochhammer_map (Int.castRingHom R)]
  exact (_root_.monic_descPochhammer ℤ n).map (Int.castRingHom R)

/-- The degree of the descending Pochhammer polynomial over any nontrivial ring is `n`. Unlike
`_root_.descPochhammer_natDegree`, this does not need `[NoZeroDivisors R]`. -/
@[simp]
theorem descPochhammer_natDegree {R : Type*} [Ring R] [Nontrivial R] (n : ℕ) :
    (descPochhammer R n).natDegree = n := by
  rw [← descPochhammer_map (Int.castRingHom R),
    (_root_.monic_descPochhammer ℤ n).natDegree_map (Int.castRingHom R),
    _root_.descPochhammer_natDegree (R := ℤ)]

/-- The degree of the descending Pochhammer polynomial over any nontrivial ring is `n`. -/
@[simp]
theorem descPochhammer_degree {R : Type*} [Ring R] [Nontrivial R] (n : ℕ) :
    (descPochhammer R n).degree = n := by
  rw [Polynomial.degree_eq_natDegree (monic_descPochhammer n).ne_zero,
    descPochhammer_natDegree n]

/-- Over a commutative ring, the falling factorial polynomial `descPochhammer R n` is the
product of the linear factors `X - j` for `j < n`. -/
theorem descPochhammer_eq_prod_range {R : Type*} [CommRing R] (n : ℕ) :
    descPochhammer R n = ∏ j ∈ Finset.range n, (X - (j : R[X])) := by
  induction n with
  | zero => simp
  | succ n ih => rw [descPochhammer_succ_right, ih, Finset.prod_range_succ]

/-- Shifting the argument of a falling factorial by one strips off its leading linear factor:
the degree `m + 1` falling factorial at `x + 1` is `(x + 1)` times the degree `m` one at `x`. -/
theorem descPochhammer_succ_eval_add_one {R : Type*} [Ring R] (m : ℕ) (x : R) :
    (descPochhammer R (m + 1)).eval (x + 1) = (x + 1) * (descPochhammer R m).eval x := by
  rw [← descPochhammer_map (Int.castRingHom R), ← descPochhammer_map (Int.castRingHom R) m,
    eval_map, eval_map, ← algebraMap_int_eq, ← aeval_def, ← aeval_def, descPochhammer_succ_left,
    map_mul, aeval_X, aeval_comp, map_sub, aeval_X, map_one, add_sub_cancel_right]

/-- Multiplying a falling factorial by its argument raises its degree by one, up to a multiple
of itself: `x · x^{underline j} = x^{underline (j+1)} + j · x^{underline j}`. -/
theorem mul_descPochhammer_eval {R : Type*} [Ring R] (j : ℕ) (x : R) :
    x * (descPochhammer R j).eval x
      = (descPochhammer R (j + 1)).eval x + (j : R) * (descPochhammer R j).eval x := by
  -- `x` commutes with every falling factorial at `x`
  have h : Commute x ((descPochhammer R j).eval x) := by
    induction j with
    | zero => simp
    | succ n ih =>
      rw [descPochhammer_succ_eval]
      exact ih.mul_right ((Commute.refl x).sub_right (Nat.cast_commute n x).symm)
  rw [descPochhammer_succ_eval, mul_sub, h.eq, (Nat.cast_commute j _).eq]
  exact (sub_add_cancel _ _).symm

/-- **Normal ordering.** If `b a = a b + 1`, as for multiplication by a coordinate `a` and the
derivative `b` with respect to it, then `aⁿ bⁿ` is the falling factorial
`(a b) (a b - 1) ⋯ (a b - n + 1)` of the Euler operator `a b`. -/
theorem pow_mul_pow_eq_descPochhammer_eval {R : Type*} [Ring R] {a b : R}
    (h : b * a = a * b + 1) (n : ℕ) :
    a ^ n * b ^ n = (descPochhammer R n).eval (a * b) := by
  -- Moving `a b` past `aⁿ` shifts it by `n`.
  have key (n : ℕ) : a * b * a ^ n = a ^ n * (a * b + n) := by
    simpa using Associative.mul_pow_eq_pow_mul_add_nsmul (a := a * b) (x := a) (c := 1)
      (by rw [mul_assoc, h]) (Commute.one_left a) n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [eq_sub_of_add_eq (mul_descPochhammer_eval n (a * b)).symm, ← ih, ← mul_assoc (a * b), key]
    simp only [pow_succ a, pow_succ' b, mul_add, add_mul, mul_assoc, (Nat.cast_commute n _).eq]
    abel

/-- The descending Pochhammer polynomial at a square-zero element keeps only its linear term:
`ε (ε - 1) ⋯ (ε - n) = (-1) ^ n n! ε`. -/
theorem descPochhammer_succ_smeval_of_sq_eq_zero {R : Type*} [Ring R] {ε : R} (hε : ε ^ 2 = 0)
    (n : ℕ) : (descPochhammer ℤ (n + 1)).smeval ε = ((-1) ^ n * n.factorial : ℤ) • ε := by
  induction n with
  | zero => simp [Polynomial.smeval_X]
  | succ n ih =>
    -- Multiplying by `ε - n` kills the square term and scales by `-n`.
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih]
    simp [Polynomial.smeval_X, Polynomial.smeval_natCast, -zsmul_eq_mul, mul_sub, ← sq, hε,
      Nat.factorial_succ, mul_add_one, -nsmul_eq_mul, ← nsmul_eq_mul' ε n]
    module

/-- The falling factorial of degree `n` at an integer is divisible by `n!`: it is `n!` times the
binomial coefficient (`Ring.descPochhammer_eq_factorial_smul_choose`). -/
theorem factorial_dvd_descPochhammer_eval (n : ℕ) (y : ℤ) :
    (n.factorial : ℤ) ∣ (descPochhammer ℤ n).eval y :=
  ⟨Ring.choose y n, by
    rw [eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]⟩

/-! ### Sums over integer intervals -/

/-- **The discrete antiderivative of a falling factorial.** Summing the degree `m` falling
factorial over the integer range `p ≤ t < q` gives the difference of the degree `m + 1` falling
factorial at the endpoints, after multiplying the sum by `m + 1`. The identity holds in any
coefficient ring; it does not require `m + 1` to be invertible.

For `q < p` the interval is empty while the endpoint difference need not vanish. -/
theorem sum_Ico_descPochhammer_eval {R : Type*} [Ring R] (m : ℕ) {p q : ℤ} (h : p ≤ q) :
    ((m : R) + 1) * ∑ t ∈ Finset.Ico p q, (descPochhammer R m).eval (t : R)
      = (descPochhammer R (m + 1)).eval (q : R)
        - (descPochhammer R (m + 1)).eval (p : R) := by
  -- Translate the integer interval to a range so that the range telescoping identity applies.
  rw [Int.Ico_eq_finset_map, Finset.sum_map, Finset.mul_sum]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  have hq : (((q - p).toNat : ℕ) : ℤ) = q - p := by omega
  have key := Finset.sum_range_sub
    (fun k : ℕ => (descPochhammer R (m + 1)).eval ((p + k : ℤ) : R))
    (q - p).toNat
  simp only [hq, Nat.cast_zero, add_zero] at key
  simp only [Int.cast_add, Int.cast_natCast, Nat.cast_add, Nat.cast_one] at key
  rw [Finset.sum_congr rfl (fun k _ => by
    have hdiff := Ring.descPochhammer_succ_succ_smeval ((p : R) + k) m
    simp only [← aeval_eq_smeval, aeval_def, algebraMap_int_eq, ← eval_map,
      descPochhammer_map, nsmul_eq_mul, Nat.cast_add_one] at hdiff
    simpa only [add_assoc, Int.cast_one] using sub_eq_iff_eq_add.mpr hdiff)] at key
  simpa using key

/-! ### An odd polynomial as a falling factorial -/

/-- **An odd polynomial as a falling factorial.**  The product
`x · (x² - 1²) (x² - 2²) ⋯ (x² - k²)` is the product `(x + k) (x + k - 1) ⋯ (x - k)` of the
`2k + 1` consecutive values centred at `x`, that is, the falling factorial of degree `2k + 1`
evaluated at `x + k`. -/
theorem mul_prod_sq_sub_sq_eq_descPochhammer_eval {R : Type*} [CommRing R] (k : ℕ) (x : R) :
    x * ∏ m ∈ Finset.range k, (x ^ 2 - ((m : R) + 1) ^ 2)
      = (descPochhammer R (2 * k + 1)).eval (x + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, Nat.cast_succ, ← add_assoc, Nat.mul_succ,
      descPochhammer_succ_eval_add_one (2 * k + 2), descPochhammer_succ_eval (2 * k + 1)]
    push_cast
    ring

/-- The product `x · (x² - 1²) ⋯ (x² - k²)` is divisible by `(2k + 1)!` at every integer `x`,
being the product `(x - k) (x - k + 1) ⋯ (x + k)` of `2k + 1` consecutive integers
(`TauCeti.factorial_dvd_descPochhammer_eval`). -/
theorem factorial_dvd_mul_prod_sq_sub_sq (k : ℕ) (x : ℤ) :
    ((2 * k + 1).factorial : ℤ) ∣ x * ∏ m ∈ Finset.range k, (x ^ 2 - ((m : ℤ) + 1) ^ 2) := by
  rw [mul_prod_sq_sub_sq_eq_descPochhammer_eval]
  exact factorial_dvd_descPochhammer_eval _ _

/-! ### An even polynomial as two falling factorials -/

/-- **An even polynomial as two falling factorials.**  The product
`(x² - 0²) (x² - 1²) ⋯ (x² - k²)` is `x` times the falling factorial of degree `2k + 1` at
`x + k`, so doubling it, as `2x = (x + k + 1) + (x - k - 1)`, splits it into the falling factorials
of degree `2k + 2` at `x + k + 1` and at `x + k`. -/
theorem two_mul_prod_sq_sub_sq_eq {R : Type*} [CommRing R] (k : ℕ) (x : R) :
    2 * ∏ m ∈ Finset.range (k + 1), (x ^ 2 - (m : R) ^ 2)
      = (descPochhammer R (2 * k + 2)).eval (x + k + 1)
        + (descPochhammer R (2 * k + 2)).eval (x + k) := by
  rw [descPochhammer_succ_eval_add_one (2 * k + 1), descPochhammer_succ_eval (2 * k + 1),
    Finset.prod_range_succ', ← mul_prod_sq_sub_sq_eq_descPochhammer_eval]
  push_cast
  ring

/-- The product `(x² - 0²) (x² - 1²) ⋯ (x² - k²)` is divisible by
`(k + 1) (2k + 1)! = (2k + 2)! / 2` at every integer `x`: twice it is a sum of two falling
factorials of degree `2k + 2` (`TauCeti.two_mul_prod_sq_sub_sq_eq`), each a multiple of
`(2k + 2)!` (`TauCeti.factorial_dvd_descPochhammer_eval`). -/
theorem mul_factorial_dvd_prod_sq_sub_sq (k : ℕ) (x : ℤ) :
    ((k + 1) * (2 * k + 1).factorial : ℤ) ∣ ∏ m ∈ Finset.range (k + 1), (x ^ 2 - (m : ℤ) ^ 2) := by
  have hfac : ((2 * k + 2).factorial : ℤ) = 2 * ((k + 1) * (2 * k + 1).factorial) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have h := dvd_add (factorial_dvd_descPochhammer_eval (2 * k + 2) (x + k + 1))
    (factorial_dvd_descPochhammer_eval (2 * k + 2) (x + k))
  rw [← two_mul_prod_sq_sub_sq_eq, hfac] at h
  exact (mul_dvd_mul_iff_left two_ne_zero).1 h

/-- The value of `(x² - 0²) (x² - 1²) ⋯ (x² - k²)` at `x = k + 1` is `(k + 1) (2k + 1)!`, which is
`(2k + 2)! / 2`. -/
theorem prod_sq_sub_sq_eq_mul_factorial {R : Type*} [CommRing R] (k : ℕ) :
    ∏ m ∈ Finset.range (k + 1), (((k + 1 : ℕ) : R) ^ 2 - (m : R) ^ 2)
      = (((k + 1) * (2 * k + 1).factorial : ℕ) : R) := by
  have hZ : ∏ m ∈ Finset.range (k + 1), (((k + 1 : ℕ) : ℤ) ^ 2 - (m : ℤ) ^ 2)
      = (((k + 1) * (2 * k + 1).factorial : ℕ) : ℤ) := by
    have h := two_mul_prod_sq_sub_sq_eq k ((k + 1 : ℕ) : ℤ)
    have e1 : ((k + 1 : ℕ) : ℤ) + k + 1 = ((2 * k + 2 : ℕ) : ℤ) := by push_cast; ring
    have e2 : ((k + 1 : ℕ) : ℤ) + k = ((2 * k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2, descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_self, Nat.descFactorial_of_lt (by omega), Nat.cast_zero, add_zero,
      Nat.factorial_succ] at h
    push_cast at h ⊢
    linarith
  simpa using congr(($hZ : R))

/-! ### A polynomial in `x (x + 1)` as a falling factorial -/

/-- **A polynomial in `x (x + 1)` as a falling factorial.**  The product
`∏_{m < k} (x - m) (x + m + 1)`, whose factors are `x (x + 1) - m (m + 1)`, is the product
`(x + k) (x + k - 1) ⋯ (x - k + 1)` of the `2k` consecutive values centred at `x + 1/2`, that is,
the falling factorial of degree `2k` evaluated at `x + k`. -/
theorem prod_sub_mul_add_add_one_eq_descPochhammer_eval {R : Type*} [CommRing R] (k : ℕ)
    (x : R) :
    ∏ m ∈ Finset.range k, (x - m) * (x + m + 1) = (descPochhammer R (2 * k)).eval (x + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.cast_succ, ← add_assoc, Nat.mul_succ,
      descPochhammer_succ_eval_add_one (2 * k + 1), descPochhammer_succ_eval (2 * k)]
    push_cast
    ring

/-- **The weighted polynomial in `x (x + 1)` as two falling factorials.**  Weighting
`∏_{m < k} (x - m) (x + m + 1)` by `2x + 1 = (x + k + 1) + (x - k)` splits it into the falling
factorials of degree `2k + 1` at `x + k + 1` and at `x + k`. -/
theorem two_mul_add_one_mul_prod_sub_mul_add_add_one_eq {R : Type*} [CommRing R] (k : ℕ)
    (x : R) :
    (2 * x + 1) * ∏ m ∈ Finset.range k, (x - m) * (x + m + 1)
      = (descPochhammer R (2 * k + 1)).eval (x + k + 1)
        + (descPochhammer R (2 * k + 1)).eval (x + k) := by
  rw [descPochhammer_succ_eval_add_one (2 * k), descPochhammer_succ_eval (2 * k),
    prod_sub_mul_add_add_one_eq_descPochhammer_eval]
  push_cast
  ring

/-- The weighted product `(2x + 1) ∏_{m < k} (x - m) (x + m + 1)` is divisible by `(2k + 1)!` at
every integer `x`, being a sum of two falling factorials of degree `2k + 1`
(`TauCeti.factorial_dvd_descPochhammer_eval`). -/
theorem factorial_dvd_two_mul_add_one_mul_prod_sub_mul_add_add_one (k : ℕ) (x : ℤ) :
    ((2 * k + 1).factorial : ℤ)
      ∣ (2 * x + 1) * ∏ m ∈ Finset.range k, (x - m) * (x + m + 1) := by
  rw [two_mul_add_one_mul_prod_sub_mul_add_add_one_eq]
  exact dvd_add (factorial_dvd_descPochhammer_eval _ _) (factorial_dvd_descPochhammer_eval _ _)

/-! ### Forward and backward differences -/

open scoped fwdDiff

/-- **One forward difference of a falling factorial.** The forward difference of the falling
factorial of degree `n + 1` is `n + 1` times the falling factorial of degree `n`. -/
theorem fwdDiff_descPochhammer_succ_eval {R : Type*} [Ring R] (n : ℕ) :
    Δ_[1] (fun x : R ↦ (descPochhammer R (n + 1)).eval x) =
      fun x ↦ ((n + 1 : ℕ) : R) * (descPochhammer R n).eval x := by
  funext x
  -- the falling factorial at `x` commutes with `x`, as it is an integral polynomial in `x`
  have hx : Commute ((descPochhammer R n).eval x) x := by
    rw [← descPochhammer_map (Int.castRingHom R), eval_map, ← algebraMap_int_eq, ← aeval_def]
    simpa using (commute_X (descPochhammer ℤ n)).symm.map (aeval x)
  rw [fwdDiff, descPochhammer_succ_eval_add_one, descPochhammer_succ_eval,
    (hx.sub_right (Nat.cast_commute n _).symm).eq, ← sub_mul, add_sub_sub_cancel,
    Nat.cast_add_one, add_comm (1 : R)]

/-- Shifting a falling factorial by one adds its forward difference. -/
theorem descPochhammer_succ_comp_X_add_one {R : Type*} [Ring R] (n : ℕ) :
    (descPochhammer R (n + 1)).comp (X + 1) =
      descPochhammer R (n + 1) + (n + 1) • descPochhammer R n := by
  -- As for Mathlib's `descPochhammer_succ_comp_X_sub_one`: prove it over `ℤ`, then map.
  suffices (descPochhammer ℤ (n + 1)).comp (X + 1) =
      descPochhammer ℤ (n + 1) + (n + 1) * descPochhammer ℤ n by
    simpa [map_comp, nsmul_eq_mul] using congr(Polynomial.map (Int.castRingHom R) $this)
  conv_lhs => rw [descPochhammer_succ_left]
  rw [mul_comp, X_comp, comp_assoc, sub_comp, X_comp, one_comp, add_sub_cancel_right, comp_X,
    descPochhammer_succ_right]
  ring

/-- **Forward differences of falling factorials.** The `k`-th forward difference of the falling
factorial `x (x - 1) ⋯ (x - j + 1)` of degree `j` is `j (j - 1) ⋯ (j - k + 1)` times the falling
factorial of degree `j - k`. In particular it vanishes for `k > j`. -/
theorem fwdDiff_iter_descPochhammer_eval {R : Type*} [Ring R] (j k : ℕ) :
    Δ_[1]^[k] (fun x : R ↦ (descPochhammer R j).eval x) =
      fun x ↦ (j.descFactorial k : R) * (descPochhammer R (j - k)).eval x := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases j with
    | zero => simp [Function.iterate_fixed]
    | succ i =>
      simp_rw [fwdDiff_descPochhammer_succ_eval, ← smul_eq_mul, ← Pi.smul_def]
      rw [fwdDiff_iter_const_smul, ih, Nat.succ_descFactorial_succ, Nat.add_sub_add_right]
      funext x
      simp [mul_assoc]

/-- **One backward difference of a rising factorial.** The backward difference of the rising
factorial `(x)_{n+1} = x (x + 1) ⋯ (x + n)` is `n + 1` times the rising factorial `(x)_n`. -/
theorem bwdDiff_ascPochhammer_succ_eval {R : Type*} [Ring R] (n : ℕ) :
    bwdDiff 1 (fun x : R ↦ (ascPochhammer R (n + 1)).eval x) =
      fun x ↦ ((n + 1 : ℕ) : R) * (ascPochhammer R n).eval x := by
  funext x
  -- evaluate the integral identity `(X + 1)_{n+1} = (X)_{n+1} + (n + 1) (X + 1)_n` at `x - 1`
  have hev (k : ℕ) (r : R) : (ascPochhammer R k).eval r = aeval r (ascPochhammer ℤ k) := by
    rw [← ascPochhammer_map (Int.castRingHom R), eval_map, ← algebraMap_int_eq, ← aeval_def]
  have h := congrArg (aeval (x - 1)) (ascPochhammer_succ_comp_X_add_one ℤ n)
  simp only [aeval_comp, map_add, map_nsmul, aeval_X, map_one, sub_add_cancel] at h
  rw [bwdDiff_apply, hev, hev, hev, h, add_sub_cancel_left, nsmul_eq_mul]

/-- **Backward differences of rising factorials.** The `k`-th backward difference of the rising
factorial `x (x + 1) ⋯ (x + j - 1)` of degree `j` is `j (j - 1) ⋯ (j - k + 1)` times the rising
factorial of degree `j - k`. In particular it vanishes for `k > j`. -/
theorem bwdDiff_iter_ascPochhammer_eval {R : Type*} [Ring R] (j k : ℕ) :
    (bwdDiff (1 : R))^[k] (fun x : R ↦ (ascPochhammer R j).eval x) =
      fun x ↦ (j.descFactorial k : R) * (ascPochhammer R (j - k)).eval x := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases j with
    | zero => simp [Function.iterate_fixed]
    | succ i =>
      simp_rw [bwdDiff_ascPochhammer_succ_eval, ← smul_eq_mul, ← Pi.smul_def]
      rw [bwdDiff_iter_const_smul, ih, Nat.succ_descFactorial_succ, Nat.add_sub_add_right]
      funext x
      simp [mul_assoc]

/-- **Powers in the falling-factorial basis.** In any ring, `x ^ m` is the sum of the
falling factorials of degree `j ≤ m` at `x`, weighted by the Stirling numbers of the second kind
`S(m, j)`. This is the ring version of `Nat.pow_eq_sum_stirlingSecond_mul_descFactorial`. -/
theorem pow_eq_sum_stirlingSecond_mul_descPochhammer_eval {R : Type*} [Ring R] (m : ℕ)
    (x : R) :
    x ^ m = ∑ j ∈ Finset.range (m + 1),
      (m.stirlingSecond j : R) * (descPochhammer R j).eval x := by
  -- the identity holds in `ℤ[X]`, since both sides agree at every natural number
  have hP : (X ^ m : ℤ[X]) =
      ∑ j ∈ Finset.range (m + 1), (m.stirlingSecond j : ℤ[X]) * descPochhammer ℤ j := by
    refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
      (f := (Nat.cast : ℕ → ℤ)) Nat.cast_injective fun n ↦ ?_)
    simp only [Set.mem_ofPred_eq, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_natCast,
      descPochhammer_eval_eq_descFactorial]
    exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial n m
  have hD (j : ℕ) : aeval x (descPochhammer ℤ j) = (descPochhammer R j).eval x := by
    rw [aeval_def, algebraMap_int_eq, eval₂_eq_eval_map, descPochhammer_map]
  simpa [hD] using congrArg (aeval x) hP

/-- The Pochhammer symbol `(c)ₖ` does not vanish when `c` is not a nonpositive integer. -/
theorem ascPochhammer_eval_ne_zero {R : Type*} [Ring R] [IsDomain R] {c : R}
    (hc : ∀ m : ℕ, c ≠ -m) (k : ℕ) : (ascPochhammer R k).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨m, -, hm⟩
  exact hc m (by rw [hm, neg_neg])

/-- The Pochhammer symbol `(1 - x)ₖ` does not vanish when `x ∉ {1, …, k}`. -/
theorem ascPochhammer_eval_one_sub_ne_zero {R : Type*} [Ring R] [IsDomain R] {x : R} {k : ℕ}
    (hx : ∀ j < k, x ≠ j + 1) : (ascPochhammer R k).eval (1 - x) ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨j, hj, hjx⟩
  exact hx j hj (by rw [hjx]; abel)

/-- The rising factorial polynomials `1, X, X (X + 1), …` are linearly independent. -/
theorem linearIndependent_ascPochhammer (R : Type*) [Semiring R] [IsRightCancelAdd R] :
    LinearIndependent R (ascPochhammer R) := by
  nontriviality R
  have hmonic (n : ℕ) : (ascPochhammer R n).Monic := by
    simpa using (monic_ascPochhammer ℕ n).map (Nat.castRingHom R)
  have hdeg (n : ℕ) : (ascPochhammer R n).degree = n := by
    have h := (monic_ascPochhammer ℕ n).degree_map (Nat.castRingHom R)
    rwa [ascPochhammer_map, degree_eq_natDegree (monic_ascPochhammer ℕ n).ne_zero,
      ascPochhammer_natDegree] at h
  exact Polynomial.Sequence.linearIndependent_of_isRightRegular_leadingCoeff
    ⟨ascPochhammer R, hdeg⟩ fun n ↦ (hmonic n).symm ▸ isRegular_one.right

/-- The falling factorial polynomials `1, X, X (X - 1), …` are linearly independent. -/
theorem linearIndependent_descPochhammer (R : Type*) [Ring R] :
    LinearIndependent R (descPochhammer R) := by
  nontriviality R
  exact Polynomial.Sequence.linearIndependent_of_isRightRegular_leadingCoeff
    ⟨descPochhammer R, descPochhammer_degree (R := R)⟩
    fun n ↦ (monic_descPochhammer (R := R) n).symm ▸ isRegular_one.right

/-- The coefficients of an expansion `∑_{k ≤ m} r k (x)_{m-k}` in falling factorials are unique. -/
theorem sum_C_mul_descPochhammer_sub_eq_iff {R : Type*} [Ring R] {m : ℕ} {r r' : ℕ → R} :
    ∑ k ∈ Finset.range (m + 1), C (r k) * descPochhammer R (m - k) =
        ∑ k ∈ Finset.range (m + 1), C (r' k) * descPochhammer R (m - k) ↔
      ∀ k ≤ m, r k = r' k := by
  refine ⟨fun h k hk ↦ ?_, fun h ↦ Finset.sum_congr rfl fun k hk ↦ by
    rw [h k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]⟩
  -- Reindex by the degree of the falling factorial, and compare coefficients.
  have hreflect (s : ℕ → R) : ∑ k ∈ Finset.range (m + 1), C (s k) * descPochhammer R (m - k) =
      ∑ i ∈ Finset.range (m + 1), s (m - i) • descPochhammer R i := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Nat.add_sub_cancel, Nat.sub_sub_self (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)),
      smul_eq_C_mul]
  rw [hreflect, hreflect] at h
  simpa only [Nat.sub_sub_self hk] using linearIndependent_iff'ₛ.1
    (linearIndependent_descPochhammer R) _ _ _ h (m - k)
    (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.sub_le m k)))

/-- A combination `∑ᵢ βᵢ (x)ᵢ` of rising factorials in which not all `βᵢ` vanish is nonzero for all
but finitely many `x`, over a commutative ring without zero divisors. -/
theorem eventually_sum_mul_ascPochhammer_eval_ne_zero_cofinite {R : Type*} [CommRing R]
    [NoZeroDivisors R] {s : Finset ℕ} {β : ℕ → R} (hβ : ∃ i ∈ s, β i ≠ 0) :
    ∀ᶠ x in Filter.cofinite, ∑ i ∈ s, β i * (ascPochhammer R i).eval x ≠ 0 := by
  obtain ⟨i, hi, h⟩ := hβ
  have : Nontrivial R := nontrivial_of_ne _ _ h
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  have hp : ∑ i ∈ s, β i • ascPochhammer R i ≠ 0 := fun h0 ↦
    h (linearIndependent_iff'.1 (linearIndependent_ascPochhammer R) s β h0 i hi)
  simpa [eval_finsetSum] using eventually_eval_ne_zero_cofinite hp

/-- The falling factorial `c (c - 1) ⋯ (c - k + 1)` does not vanish when `c` is not a natural
number. -/
theorem descPochhammer_eval_ne_zero {R : Type*} [Ring R] [IsDomain R] {c : R}
    (hc : ∀ m : ℕ, c ≠ m) (k : ℕ) : (descPochhammer R k).eval c ≠ 0 := by
  have h := ascPochhammer_eval_ne_zero (c := -c) (fun m hm ↦ hc m (neg_inj.mp hm)) k
  rw [ascPochhammer_eval_neg_eq_descPochhammer] at h
  exact right_ne_zero_of_mul h

/-- A relation `P(k) f(k) = Q(k) g(k)` that holds for large `k : ℕ` holds for every `k` once `P`
and `Q` are multiplied by the descending Pochhammer polynomial `X (X - 1) ⋯ (X - N + 1)`, which
vanishes at `0, …, N - 1`. -/
theorem exists_forall_descPochhammer_mul_of_eventually {R : Type*} [CommRing R] {f g : ℕ → R}
    {P Q : R[X]} (h : ∀ᶠ k : ℕ in Filter.atTop, P.eval (k : R) * f k = Q.eval (k : R) * g k) :
    ∃ N : ℕ, ∀ k : ℕ, (descPochhammer R N * P).eval (k : R) * f k =
      (descPochhammer R N * Q).eval (k : R) * g k := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine ⟨N, fun k ↦ ?_⟩
  simp only [eval_mul, descPochhammer_eval_eq_descFactorial, mul_assoc]
  rcases lt_or_ge k N with hk | hk
  · simp [Nat.descFactorial_eq_zero_iff_lt.2 hk]
  · rw [hN k hk]

/-- **The Chu–Vandermonde identity** for falling factorials of commuting elements of a ring:
`∑_{j ≤ n} C(n, j) u^{(j)} v^{(n - j)} = (u + v)^{(n)}`, where `u^{(j)}` is the falling factorial
`(descPochhammer R j).eval u`. It is Mathlib's `Ring.descPochhammer_smeval_add`, written with
polynomial evaluation. -/
theorem sum_choose_mul_descPochhammer_eval {R : Type*} [Ring R] (n : ℕ) {u v : R}
    (h : Commute u v) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * (descPochhammer R j).eval u *
      (descPochhammer R (n - j)).eval v = (descPochhammer R n).eval (u + v) := by
  have hbridge (k : ℕ) (r : R) : (descPochhammer R k).eval r = (descPochhammer ℤ k).smeval r := by
    rw [descPochhammer_smeval_eq_ascPochhammer, ascPochhammer_smeval_eq_eval,
      descPochhammer_eval_eq_ascPochhammer]
  rw [hbridge, Ring.descPochhammer_smeval_add n h,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hbridge, hbridge, mul_assoc]

/-- **The Chu–Vandermonde identity** for rising factorials of commuting elements of a ring. -/
theorem sum_choose_mul_ascPochhammer_eval {R : Type*} [Ring R] (n : ℕ) {u v : R}
    (h : Commute u v) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * (ascPochhammer R j).eval u *
      (ascPochhammer R (n - j)).eval v = (ascPochhammer R n).eval (u + v) := by
  rw [← neg_neg u, ← neg_neg v, ← neg_add, ascPochhammer_eval_neg_eq_descPochhammer,
    ← sum_choose_mul_descPochhammer_eval n h.neg_left.neg_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j + (n - j) = n := Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  have hs : (-1 : R) ^ n = (-1) ^ j * (-1) ^ (n - j) := by rw [← pow_add, hjn]
  rw [ascPochhammer_eval_neg_eq_descPochhammer, ascPochhammer_eval_neg_eq_descPochhammer, hs]
  have hsign (x : R) : Commute x ((-1 : R) ^ (n - j)) :=
    (Commute.one_right x).neg_right.pow_right _
  rw [(Nat.cast_commute (n.choose j) ((-1 : R) ^ j)).left_comm, mul_assoc,
    (hsign _).left_comm, mul_assoc ((-1 : R) ^ j) ((-1 : R) ^ (n - j))]

/-- **The recurrence of `C(n, k) x^{(k)}` in `k`**: for natural numbers `n` and `k` and `x : R`,
`C(n, k + 1) x^{(k + 1)} (k + 1) = C(n, k) x^{(k)} (n - k) (x - k)`, where `x^{(k)}` is the
falling factorial `(descPochhammer R k).eval x`. -/
theorem _root_.Nat.choose_succ_mul_descPochhammer_succ_eval {R : Type*} [Ring R] (n k : ℕ)
    (x : R) :
    (n.choose (k + 1) : R) * (descPochhammer R (k + 1)).eval x * (k + 1) =
      n.choose k * (descPochhammer R k).eval x * ((n - k : ℕ) * (x - k)) := by
  rw [descPochhammer_succ_eval]
  calc (n.choose (k + 1) : R) * ((descPochhammer R k).eval x * (x - k)) * (k + 1)
      = ((n.choose (k + 1) * (k + 1) : ℕ) : R) * ((descPochhammer R k).eval x * (x - k)) := by
        rw [← Nat.cast_succ, mul_assoc, ← (Nat.cast_commute (k + 1) _).eq, ← mul_assoc,
          ← Nat.cast_mul]
    _ = n.choose k * ((n - k : ℕ) * ((descPochhammer R k).eval x * (x - k))) := by
        rw [Nat.choose_succ_right_eq, Nat.cast_mul, mul_assoc]
    _ = n.choose k * (descPochhammer R k).eval x * ((n - k : ℕ) * (x - k)) := by
        rw [← mul_assoc ((n - k : ℕ) : R), (Nat.cast_commute (n - k) _).eq, mul_assoc,
          ← mul_assoc]

section Ascending

variable {R : Type*}

/-- `(x)ₖ₊ₘ = (x)ₖ (x + k)ₘ`. -/
theorem ascPochhammer_add_eval [Semiring R] (x : R) (k m : ℕ) :
    (ascPochhammer R (k + m)).eval x =
      (ascPochhammer R k).eval x * (ascPochhammer R m).eval (x + k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval, mul_assoc,
      Nat.cast_add, add_assoc]

/-- `(x)ₙ = (x)ₖ (x + k)ₙ₋ₖ` for `k ≤ n`: `TauCeti.ascPochhammer_add_eval` with the degree split
at `k`. -/
theorem ascPochhammer_eval_eq_mul_of_le [Semiring R] (x : R) {k n : ℕ} (hkn : k ≤ n) :
    (ascPochhammer R n).eval x =
      (ascPochhammer R k).eval x * (ascPochhammer R (n - k)).eval (x + k) := by
  rw [← ascPochhammer_add_eval, Nat.add_sub_cancel' hkn]

/-- `(x + j)ₙ₋ⱼ = (x + j)ₖ₋ⱼ (x + k)ₙ₋ₖ` for `j ≤ k ≤ n`: the factors `x + j, …, x + n − 1` split
at `x + k`. -/
theorem ascPochhammer_eval_add_eq_mul_of_le [Semiring R] (x : R) {j k n : ℕ} (hjk : j ≤ k)
    (hkn : k ≤ n) :
    (ascPochhammer R (n - j)).eval (x + j) =
      (ascPochhammer R (k - j)).eval (x + j) * (ascPochhammer R (n - k)).eval (x + k) := by
  rw [ascPochhammer_eval_eq_mul_of_le (x + j) (Nat.sub_le_sub_right hkn j),
    Nat.sub_sub_sub_cancel_right hjk, add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' hjk]

/-- If `(x)ₙ ≠ 0`, then `(x)ₖ ≠ 0` for every `k ≤ n`, since `(x)ₙ = (x)ₖ (x + k)ₙ₋ₖ`. -/
theorem ascPochhammer_eval_ne_zero_of_le [Semiring R] {x : R} {k n : ℕ} (hkn : k ≤ n)
    (h : (ascPochhammer R n).eval x ≠ 0) : (ascPochhammer R k).eval x ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [ascPochhammer_add_eval] at h
  exact left_ne_zero_of_mul h

/-- If `(x)ₙ ≠ 0`, then no block of consecutive factors vanishes: `(x + i)ₖ ≠ 0` whenever
`i + k ≤ n`. -/
theorem ascPochhammer_eval_add_ne_zero_of_add_le [Semiring R] {x : R} {i k n : ℕ}
    (hik : i + k ≤ n) (h : (ascPochhammer R n).eval x ≠ 0) :
    (ascPochhammer R k).eval (x + i) ≠ 0 := by
  have := ascPochhammer_eval_ne_zero_of_le hik h
  rw [ascPochhammer_add_eval] at this
  exact right_ne_zero_of_mul this

/-- `(x)ₙ₊₁ = x (x + 1)ₙ`: the rising factorial with its first factor split off, the
counterpart of Mathlib's `ascPochhammer_succ_eval`, which splits off the last one. -/
theorem ascPochhammer_succ_eval_left [Semiring R] (n : ℕ) (x : R) :
    (ascPochhammer R (n + 1)).eval x = x * (ascPochhammer R n).eval (x + 1) := by
  rw [ascPochhammer_succ_eval, ascPochhammer_eval_succ]

/-- The backward difference in `x` of the normalized product `(x)ₙ₊₁ (y)ₙ₊₁ / (n + 1)!` of two
rising factorials is `y (x)ₙ (y + 1)ₙ / n!`. -/
theorem bwdDiff_ascPochhammer_mul_ascPochhammer_div_factorial {K : Type*} [Field K] [CharZero K]
    (y : K) (n : ℕ) :
    bwdDiff 1 (fun x : K ↦ (ascPochhammer K (n + 1)).eval x * (ascPochhammer K (n + 1)).eval y /
        (n + 1).factorial) =
      fun x ↦ y * ((ascPochhammer K n).eval x * (ascPochhammer K n).eval (y + 1) /
        n.factorial) := by
  funext x
  have h := congrFun (bwdDiff_ascPochhammer_succ_eval (R := K) n) x
  rw [bwdDiff_apply] at h ⊢
  have hn : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have hn' : (n + 1 : K) ≠ 0 := Nat.cast_add_one_ne_zero n
  rw [ascPochhammer_succ_eval_left n y, Nat.factorial_succ]
  push_cast at h ⊢
  field_simp
  linear_combination y * (ascPochhammer K n).eval (y + 1) * h

/-- Splitting off the first two factors after adjoining the last factor to `(x)ₘ₊₁`. -/
theorem ascPochhammer_succ_eval_mul_add [Semiring R] (x : R) (m : ℕ) :
    (ascPochhammer R (m + 1)).eval x * (x + m + 1) =
      x * (x + 1) * (ascPochhammer R m).eval (x + 2) := by
  rw [add_assoc, ← Nat.cast_succ, ← ascPochhammer_succ_eval, ascPochhammer_succ_eval_left,
    ascPochhammer_succ_eval_left, add_assoc, one_add_one_eq_two, mul_assoc]

/-- Over a commutative semiring, the rising factorial polynomial `ascPochhammer R n` is the
product of the linear factors `X + j` for `j < n`, the ascending counterpart of
`descPochhammer_eq_prod_range`. -/
theorem ascPochhammer_eq_prod_range [CommSemiring R] (n : ℕ) :
    ascPochhammer R n = ∏ j ∈ Finset.range n, (X + (j : R[X])) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_right, ih, Finset.prod_range_succ]

/-- The rising factorial `(x)ₙ` is the product `x (x + 1) ⋯ (x + n - 1)` over
`Finset.range n`, the ascending counterpart of `descPochhammer_eval_eq_prod_range`. -/
theorem ascPochhammer_eval_eq_prod_range [CommSemiring R] (n : ℕ) (x : R) :
    (ascPochhammer R n).eval x = ∏ j ∈ Finset.range n, (x + j) := by
  simp [ascPochhammer_eq_prod_range, eval_prod]

/-- In an ordered semiring, the rising factorial `(x)ₙ` of a nonnegative element is nonnegative,
the weak form of Mathlib's `ascPochhammer_pos`. -/
theorem ascPochhammer_eval_nonneg [Semiring R] [PartialOrder R] [IsOrderedRing R] {x : R}
    (hx : 0 ≤ x) (n : ℕ) : 0 ≤ (ascPochhammer R n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (add_nonneg hx n.cast_nonneg)

/-- The multiplication formula for rising factorials on an equally spaced grid. -/
theorem prod_ascPochhammer_eval_div {K : Type*} [Semifield K] (x : K) (m n : ℕ) :
    ∏ i ∈ Finset.range m, (ascPochhammer K n).eval ((x + i) / m) =
      (ascPochhammer K (n * m)).eval x / (m : K) ^ (n * m) := by
  by_cases hm : (m : K) = 0
  · rcases eq_or_ne m 0 with rfl | hm'
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp [hm, hm', hn]
  simp_rw [ascPochhammer_eval_eq_prod_range]
  rw [Finset.prod_comm]
  have hterm (i j : ℕ) : (x + i) / (m : K) + j = (x + (i + m * j : ℕ)) / m := by
    simpa only [Nat.cast_add, Nat.cast_mul, add_assoc, mul_comm (j : K)] using
      div_add' (x + i) (j : K) (m : K) hm
  simp_rw [hterm, Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_range, ← pow_mul]
  rw [Nat.mul_comm m n]
  congr 1
  -- The factor in column `i` and row `j` has index `i + m * j` in the full product.
  have h := (finProdFinEquiv (m := n) (n := m)).prod_comp
    (fun k : Fin (n * m) ↦ x + (k.val : K))
  simp_rw [← Fin.prod_univ_eq_prod_range]
  simpa only [Fintype.prod_prod_type, finProdFinEquiv_apply_val] using h

/-- The **duplication formula** for rising factorials: `(2x)₂ₖ = 4ᵏ (x)ₖ (x + 1/2)ₖ`. -/
theorem ascPochhammer_eval_two_mul {K : Type*} [Semifield K] (x : K) (k : ℕ) :
    (ascPochhammer K (2 * k)).eval (2 * x) =
      4 ^ k * (ascPochhammer K k).eval x * (ascPochhammer K k).eval (x + 1 / 2) := by
  by_cases h2 : (2 : K) = 0
  · -- in characteristic two both sides vanish for `k ≠ 0`
    have h4 : (4 : K) = 0 := by rw [show (4 : K) = 2 * 2 by norm_num, h2, mul_zero]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    simp [h2, h4, hk]
  have h := prod_ascPochhammer_eval_div (2 * x) 2 k
  rw [Finset.prod_range_succ, Finset.prod_range_one, Nat.cast_zero, Nat.cast_one, add_zero,
    Nat.cast_ofNat, mul_div_cancel_left₀ x h2, add_div, mul_div_cancel_left₀ x h2,
    mul_comm k 2, eq_div_iff (pow_ne_zero _ h2)] at h
  rw [← h, pow_mul, show (2 : K) ^ 2 = 4 by norm_num]
  ring

/-- In characteristic two, `(x)ₘ 4ᵐ m!` and `k!` both vanish for `m ≥ 1` and `k ≥ 2`. -/
private theorem ascPochhammer_eval_mul_four_pow_mul_factorial_of_two_eq_zero {K : Type*}
    [Semifield K] (h2 : (2 : K) = 0) (x : K) {m k : ℕ} (hm : m ≠ 0) (hk : 2 ≤ k) :
    (ascPochhammer K m).eval x * (4 ^ m * m.factorial) = k.factorial := by
  have h4 : (4 : K) = 0 := by rw [show (4 : K) = 2 * 2 by norm_num, h2, mul_zero]
  rw [h4, zero_pow hm, zero_mul, mul_zero,
    Nat.cast_factorial_eq_zero_of_le two_pos (by exact_mod_cast h2) hk]

/-- `(1/2)ₘ 4ᵐ m! = (2m)!`, the duplication formula `(1)₂ₘ = 4ᵐ (1/2)ₘ (1)ₘ`. In characteristic
two both sides vanish for `m ≥ 1`. -/
theorem ascPochhammer_eval_one_half_mul_four_pow_mul_factorial {K : Type*} [Semifield K]
    (m : ℕ) :
    (ascPochhammer K m).eval (1 / 2) * (4 ^ m * m.factorial) = (2 * m).factorial := by
  by_cases h2 : (2 : K) = 0
  · rcases eq_or_ne m 0 with rfl | hm
    · simp
    exact ascPochhammer_eval_mul_four_pow_mul_factorial_of_two_eq_zero h2 _ hm (by omega)
  have : NeZero (2 : K) := ⟨h2⟩
  have h := ascPochhammer_eval_two_mul (1 / 2 : K) m
  rw [mul_one_div_cancel h2, add_halves, ascPochhammer_eval_one, ascPochhammer_eval_one] at h
  rw [h]
  ring

/-- `(3/2)ₘ 4ᵐ m! = (2m + 1)!`, the duplication formula `(2)₂ₘ = 4ᵐ (1)ₘ (3/2)ₘ`. In
characteristic two both sides vanish for `m ≥ 1`. -/
theorem ascPochhammer_eval_three_halves_mul_four_pow_mul_factorial {K : Type*} [Semifield K]
    (m : ℕ) :
    (ascPochhammer K m).eval (3 / 2) * (4 ^ m * m.factorial) = (2 * m + 1).factorial := by
  by_cases h2 : (2 : K) = 0
  · rcases eq_or_ne m 0 with rfl | hm
    · simp
    exact ascPochhammer_eval_mul_four_pow_mul_factorial_of_two_eq_zero h2 _ hm (by omega)
  have h := ascPochhammer_eval_two_mul (1 : K) m
  have h1 := ascPochhammer_succ_eval_left (2 * m) (1 : K)
  rw [ascPochhammer_eval_one, one_mul, one_add_one_eq_two] at h1
  have h3 : (1 : K) + 1 / 2 = 3 / 2 := by
    rw [eq_div_iff h2, add_mul, one_div_mul_cancel h2]
    norm_num
  rw [mul_one, h3, ascPochhammer_eval_one, ← h1] at h
  rw [h]
  ring

/-- The falling factorial at `-r` is the signed rising factorial at `r`:
`(-r)^(n↓) = (-1)ⁿ r^(n↑)`, the companion of Mathlib's
`ascPochhammer_eval_neg_eq_descPochhammer`. -/
theorem descPochhammer_eval_neg [Ring R] (r : R) (n : ℕ) :
    (descPochhammer R n).eval (-r) = (-1) ^ n * (ascPochhammer R n).eval r := by
  have h := ascPochhammer_eval_neg_eq_descPochhammer (R := R) (-r) n
  rw [neg_neg] at h
  rw [h, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨n, rfl⟩, one_mul]

/-- The absolute value of the falling factorial of degree `n` at `-x`, for `x ≥ 0`, is the rising
factorial of degree `n` at `x`. -/
theorem abs_descPochhammer_eval_neg [Ring R] [LinearOrder R] [IsOrderedRing R] {x : R}
    (hx : 0 ≤ x) (n : ℕ) :
    |(descPochhammer R n).eval (-x)| = (ascPochhammer R n).eval x := by
  rw [descPochhammer_eval_neg, abs_mul, abs_neg_one_pow, one_mul,
    abs_of_nonneg (ascPochhammer_eval_nonneg hx n)]

/-- The falling factorial at `-1`: `(−1)(−2)⋯(−n) = (−1)ⁿ n!`. -/
@[simp]
theorem descPochhammer_eval_neg_one [Ring R] (n : ℕ) :
    (descPochhammer R n).eval (-1) = (-1) ^ n * n.factorial := by
  rw [descPochhammer_eval_neg, ascPochhammer_eval_one]

/-- The absolute value of the falling factorial at `-1` is `n!`. -/
theorem abs_descPochhammer_eval_neg_one [Ring R] [LinearOrder R] [IsOrderedRing R] (n : ℕ) :
    |(descPochhammer R n).eval (-1)| = n.factorial := by
  rw [abs_descPochhammer_eval_neg zero_le_one, ascPochhammer_eval_one]

/-- Multiplying the rising factorial by its next factor gives
`(n + k) (n)ₖ = n k! C(n + k, k)`, including at `n = 0`. -/
theorem add_mul_ascPochhammer_eval_natCast [Semiring R] (n k : ℕ) :
    ((n : R) + k) * (ascPochhammer R k).eval (n : R) =
      (n : R) * k.factorial * (n + k).choose k := by
  have h := (Nat.succ_ascFactorial n k).symm
  rw [Nat.ascFactorial_eq_factorial_mul_choose, ← mul_assoc] at h
  rw [ascPochhammer_nat_eq_natCast_ascFactorial]
  exact_mod_cast congrArg (Nat.cast : ℕ → R) h

/-- `(−n)ₖ = (−1)ᵏ k! C(n, k)`. -/
theorem ascPochhammer_eval_neg_natCast [Ring R] (n k : ℕ) :
    (ascPochhammer R k).eval (-(n : R)) = (-1) ^ k * k.factorial * n.choose k := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]

/-- Duplication at a negative half-integer, including the terminating range `n < 2j`. -/
theorem _root_.Nat.ascPochhammer_eval_neg_half_mul {K : Type*} [Field K] (n j : ℕ) :
    4 ^ j * ((ascPochhammer K j).eval (-(n : K) / 2) *
      (ascPochhammer K j).eval ((1 - (n : K)) / 2)) =
        (ascPochhammer K (2 * j)).eval (-(n : K)) := by
  by_cases h : (2 : K) = 0
  · cases j with
    | zero => simp
    | succ j =>
      have h4 : (4 : K) = 0 := by rw [show (4 : K) = 2 * 2 by norm_num, h, mul_zero]
      rw [h4, zero_pow (Nat.succ_ne_zero _), zero_mul, ascPochhammer_eval_neg_natCast,
        mul_add_one, Nat.factorial_succ (2 * j + 1)]
      push_cast
      simp [h, one_add_one_eq_two]
  rw [← mul_assoc, ← show -(n : K) / 2 + 1 / 2 = (1 - (n : K)) / 2 by ring,
    ← ascPochhammer_eval_two_mul, mul_div_cancel₀ _ h]

/-- The factorial form of negative half-integer duplication for `n = 2j + m`. -/
theorem _root_.Nat.ascPochhammer_eval_neg_half_mul_factorial {K : Type*} [Field K] (j m : ℕ) :
    (ascPochhammer K j).eval (-((2 * j + m : ℕ) : K) / 2) *
        (ascPochhammer K j).eval ((1 - ((2 * j + m : ℕ) : K)) / 2) *
          (4 ^ j * m.factorial) = (2 * j + m).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (2 * j) m)
  rw [Nat.add_sub_cancel_left] at h
  rw [← mul_assoc, mul_comm _ (4 ^ j), Nat.ascPochhammer_eval_neg_half_mul]
  rw [ascPochhammer_eval_neg_natCast, (even_two_mul j).neg_one_pow, one_mul,
    mul_comm (↑(2 * j).factorial : K)]
  exact_mod_cast congrArg (Nat.cast : ℕ → K) h

/-- At two negated natural numbers the signs cancel, so the product of the rising
factorials of length `k` equals the product of the corresponding falling factorials. -/
theorem _root_.Nat.ascPochhammer_eval_neg_natCast_mul_eval_neg_natCast [Ring R] (a b k : ℕ) :
    (ascPochhammer R k).eval (-(a : R)) * (ascPochhammer R k).eval (-(b : R)) =
      ((a.descFactorial k * b.descFactorial k : ℕ) : R) := by
  simp only [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]
  rw [mul_assoc, (Nat.cast_commute (a.descFactorial k) ((-1 : R) ^ k)).left_comm,
    neg_one_pow_mul_neg_one_pow_mul, Nat.cast_mul]

/-- `(−n)ₖ = (−1)ᵏ k! C(n, k)` does not vanish for `k ≤ n` in a ring of characteristic zero:
the terminating Pochhammer factors of a hypergeometric sum in the parameter `−n` can be
cancelled up to degree `n`. -/
theorem ascPochhammer_eval_neg_natCast_ne_zero [Ring R] [CharZero R] {n k : ℕ} (hk : k ≤ n) :
    (ascPochhammer R k).eval (-(n : R)) ≠ 0 := by
  rw [ascPochhammer_eval_neg_natCast, mul_assoc, ← Nat.cast_mul, Ne,
    (isUnit_neg_one.pow k).mul_right_eq_zero, Nat.cast_eq_zero]
  exact mul_ne_zero k.factorial_ne_zero (Nat.choose_pos hk).ne'

/-- `(−b − k + 1)ₖ = (−1)ᵏ (b)ₖ`. -/
theorem ascPochhammer_eval_neg_sub_add_one [Ring R] (b : R) (k : ℕ) :
    (ascPochhammer R k).eval (-b - k + 1) = (-1) ^ k * (ascPochhammer R k).eval b := by
  -- `-b - k + 1` is `-r` for `r = b + k - 1`, and the falling factorial of `r` of length `k`
  -- is the rising factorial from `r - k + 1 = b`.
  have hneg : -b - k + 1 = -(b + k - 1) := by abel
  have hshift : b + k - 1 - k + 1 = b := by abel
  rw [hneg, ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_ascPochhammer,
    hshift]

/-- The shifted reflection `(1 − x − n + j)ₙ₋ⱼ = (−1)ⁿ⁻ʲ (x)ₙ₋ⱼ`. -/
theorem ascPochhammer_eval_one_sub_sub_add [Ring R] (x : R) (n j : ℕ) :
    (ascPochhammer R (n - j)).eval (1 - x - n + j) =
      (-1) ^ (n - j) * (ascPochhammer R (n - j)).eval x := by
  rcases le_or_gt j n with hj | hj
  · rw [← ascPochhammer_eval_neg_sub_add_one, Nat.cast_sub hj]
    congr 1
    abel
  · simp [Nat.sub_eq_zero_of_le hj.le]

/-- The reflection of a rising factorial: `(x)ⱼ (1 − m − x)ₘ₋ⱼ = (−1)^{m−j} (x)ₘ` for `j ≤ m`. Its
second factor is `(x + j)ₘ₋ⱼ = (x + j) ⋯ (x + m − 1)` read backwards with the signs changed.
Adapted from `pochhammerProduct_reflect_mul` in
`DLMF/GeneralizedHypergeometric/Basic/SeriesProperties.lean` of B. Braams' lean-DLMF
(<https://github.com/bjbraams/lean-DLMF>, Apache-2.0). -/
theorem ascPochhammer_eval_mul_ascPochhammer_eval_one_sub_sub [Ring R] (x : R) {m j : ℕ}
    (hj : j ≤ m) :
    (ascPochhammer R j).eval x * (ascPochhammer R (m - j)).eval (1 - m - x) =
      (-1) ^ (m - j) * (ascPochhammer R m).eval x := by
  have h := ascPochhammer_eval_neg_sub_add_one (x + j) (m - j)
  have harg : -(x + j) - ((m - j : ℕ) : R) + 1 = 1 - m - x := by rw [Nat.cast_sub hj]; abel
  rw [harg] at h
  rw [h, ← mul_assoc, ← ((Commute.neg_one_left ((ascPochhammer R j).eval x)).pow_left _).eq,
    mul_assoc, ← ascPochhammer_eval_eq_mul_of_le x hj]

/-- **The Chu–Vandermonde identity** in Pochhammer form:
`∑ₖ (−1)ᵏ C(n, k) (b)ₖ (c + k)ₙ₋ₖ = (c − b)ₙ`. It is Mathlib's `Ring.descPochhammer_smeval_add`
at `r = −b`, `s = c + n − 1`, rewritten with ascending Pochhammer symbols. -/
theorem sum_neg_one_pow_mul_choose_ascPochhammer [CommRing R] (n : ℕ) (b c : R) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * n.choose k * (ascPochhammer R k).eval b *
      (ascPochhammer R (n - k)).eval (c + k) = (ascPochhammer R n).eval (c - b) := by
  have hD (r : R) (m : ℕ) :
      (descPochhammer ℤ m).smeval r = (ascPochhammer R m).eval (r - m + 1) := by
    rw [descPochhammer_smeval_eq_ascPochhammer, ascPochhammer_smeval_eq_eval]
  have h := Ring.descPochhammer_smeval_add (r := -b) (s := c + n - 1) n (Commute.all _ _)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [hD] at h
  have hcb : -b + (c + n - 1) - n + 1 = c - b := by ring
  rw [hcb] at h
  rw [h]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hck : c + (n : R) - 1 - ((n : R) - k) + 1 = c + k := by ring
  rw [ascPochhammer_eval_neg_sub_add_one, Nat.cast_sub hk', hck]
  ring

open Finset in
/-- **Chu–Vandermonde** with falling factorials: the sum of
`C(n, i) x (x − 1) ⋯ (x − i + 1) / (c)ᵢ` over `i ≤ n` is `(c + x)ₙ / (c)ₙ` when `(c)ₙ ≠ 0`. -/
theorem _root_.Nat.sum_choose_mul_descPochhammer_eval_div {K : Type*} [Field K]
    (n : ℕ) (x : K) {c : K}
    (hc : (ascPochhammer K n).eval c ≠ 0) :
    ∑ i ∈ range (n + 1), n.choose i * (descPochhammer K i).eval x / (ascPochhammer K i).eval c =
      (ascPochhammer K n).eval (c + x) / (ascPochhammer K n).eval c := by
  rw [eq_div_iff hc, sum_mul, ← sub_neg_eq_add, ← sum_neg_one_pow_mul_choose_ascPochhammer]
  refine sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have hci := ascPochhammer_eval_ne_zero_of_le hin hc
  rw [ascPochhammer_eval_eq_mul_of_le c hin, ascPochhammer_eval_neg_eq_descPochhammer]
  have hsign : (-1 : K) ^ i * (-1) ^ i = 1 := by rw [← mul_pow]; simp
  rw [← mul_assoc, div_mul_cancel₀ _ hci, mul_mul_mul_comm _ _ ((-1 : K) ^ i) _, hsign,
    one_mul]

/-- The expansion of `(−x)ₖ / (−N)ₖ` in the basis `(x − N)ⱼ / (−N)ⱼ`, for natural numbers
`k ≤ N` in a field of characteristic zero:
`(−x)ₖ / (−N)ₖ = ∑ⱼ (−1)ʲ C(k, j) (x − N)ⱼ / (−N)ⱼ`. It is the Chu–Vandermonde identity
`TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer` at `b = x − N`, `c = −N`. -/
theorem ascPochhammer_eval_neg_div {K : Type*} [Field K] [CharZero K] {N k : ℕ} (hk : k ≤ N)
    (x : K) :
    (ascPochhammer K k).eval (-x) / (ascPochhammer K k).eval (-(N : K)) =
      ∑ j ∈ Finset.range (k + 1), (-1) ^ j * k.choose j *
        ((ascPochhammer K j).eval (x - N) / (ascPochhammer K j).eval (-(N : K))) := by
  have hx : -x = -(N : K) - (x - N) := by ring
  rw [div_eq_iff (ascPochhammer_eval_neg_natCast_ne_zero hk), hx,
    ← sum_neg_one_pow_mul_choose_ascPochhammer, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hj0 := ascPochhammer_eval_neg_natCast_ne_zero (R := K) (hjk.trans hk)
  rw [ascPochhammer_eval_eq_mul_of_le (-(N : K)) hjk]
  field_simp

/-- The sums `Sₙ = ∑_{k<n} (a + k + 1)_{n−k−1} zᵏ` satisfy `S_{n+1} = (a + n) Sₙ + zⁿ`. -/
theorem sum_range_succ_ascPochhammer_mul_pow [Semiring R] (a z : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (ascPochhammer R (n + 1 - k - 1)).eval (a + k + 1) * z ^ k =
      (a + n) * ∑ k ∈ Finset.range n, (ascPochhammer R (n - k - 1)).eval (a + k + 1) * z ^ k +
        z ^ n := by
  -- The last term `k = n` has the empty Pochhammer symbol.
  have hlast : n + 1 - n - 1 = 0 := by omega
  rw [Finset.sum_range_succ, hlast, ascPochhammer_zero, eval_one, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k < n := Finset.mem_range.mp hk
  -- For `k < n` the Pochhammer length `n + 1 - k - 1` is one more than `n - k - 1`.
  have hlen : n + 1 - k - 1 = n - k - 1 + 1 := by omega
  -- The new factor `a + k + 1 + (n - k - 1)` is `a + n`, by an identity in `ℕ` cast to `R`.
  have hn : k + 1 + (n - k - 1) = n := by omega
  have hsum : (k : R) + 1 + ((n - k - 1 : ℕ) : R) = n := by
    simpa only [Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast : ℕ → R) hn
  have hfac : a + k + 1 + ((n - k - 1 : ℕ) : R) = a + n := by
    simpa only [add_assoc] using congrArg (fun x : R => a + x) hsum
  -- The factor `a + n` commutes with the rising factorial at `a + k + 1`.
  have hc : Commute ((ascPochhammer R (n - k - 1)).eval (a + k + 1)) (a + n) := by
    rw [← hfac, ← ascPochhammer_smeval_eq_eval]
    exact smeval_commute_left ℕ _ ((Commute.refl _).add_right (Nat.cast_commute _ _).symm)
  rw [hlen, ascPochhammer_succ_eval, hfac, hc.eq, mul_assoc]

/-- The reindexing behind downward recurrences: `(a − n + k + 1)_{n−k−1}` is `f (n − 1 − k)`
for `f j = (a − j)ⱼ`. For `n ≤ k` both lengths truncate to `0` and both sides are `1`. -/
theorem ascPochhammer_eval_sub_natCast_add_add_one [Ring R] (a : R) (n k : ℕ) :
    (ascPochhammer R (n - k - 1)).eval (a - n + k + 1) =
      (ascPochhammer R (n - 1 - k)).eval (a - ((n - 1 - k : ℕ) : R)) := by
  have hlen : n - k - 1 = n - 1 - k := by omega
  rw [hlen]
  rcases lt_or_ge k n with hk | hk
  · congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    abel
  · have h0 : n - 1 - k = 0 := by omega
    rw [h0, ascPochhammer_zero, eval_one, eval_one]

/-- `(−a)ₖ (a)ₖ = (−1)ᵏ ∏_{l<k} (a² − l²)`. -/
theorem ascPochhammer_eval_neg_mul_ascPochhammer_eval [CommRing R] (a : R) (k : ℕ) :
    (ascPochhammer R k).eval (-a) * (ascPochhammer R k).eval a =
      (-1) ^ k * ∏ l ∈ Finset.range k, (a ^ 2 - (l : R) ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Finset.prod_range_succ, pow_succ]
    linear_combination ((-a + k) * (a + k)) * ih

/-- `(−a)ₖ (a + 2)ₖ = (−1)ᵏ ∏_{l<k} ((a + 1)² − (l + 1)²)`. -/
theorem ascPochhammer_eval_neg_mul_ascPochhammer_eval_add_two [CommRing R] (a : R) (k : ℕ) :
    (ascPochhammer R k).eval (-a) * (ascPochhammer R k).eval (a + 2) =
      (-1) ^ k * ∏ l ∈ Finset.range k, ((a + 1) ^ 2 - ((l : R) + 1) ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Finset.prod_range_succ, pow_succ]
    linear_combination ((-a + k) * (a + 2 + k)) * ih

/-- The rising factorial of length `2k` from `a − k + 1` is the product of the falling factorial
of length `k` from `a` and the rising factorial of length `k` from `a + 1`:
`(a − k + 1)₂ₖ = (−1)ᵏ (−a)ₖ (a + 1)ₖ`. Over `ℂ` it is the polynomial form of
`Γ(a + k + 1) / Γ(a − k + 1)`. -/
theorem ascPochhammer_two_mul_eval_sub_natCast_add_one [Ring R] (a : R) (k : ℕ) :
    (ascPochhammer R (2 * k)).eval (a - k + 1) =
      (-1) ^ k * (ascPochhammer R k).eval (-a) * (ascPochhammer R k).eval (a + 1) := by
  rw [two_mul, ascPochhammer_add_eval, ascPochhammer_eval_neg_eq_descPochhammer,
    descPochhammer_eval_eq_ascPochhammer, show a - k + 1 + k = a + 1 by abel, ← mul_assoc,
    ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- `2ᵏ (b/2)ₖ = ∏_{l<k} (2l + b)`. -/
theorem two_pow_mul_ascPochhammer_eval_div_two {K : Type*} [Field K] [NeZero (2 : K)] (b : K)
    (k : ℕ) :
    2 ^ k * (ascPochhammer K k).eval (b / 2) = ∏ l ∈ Finset.range k, (2 * (l : K) + b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, Finset.prod_range_succ, pow_succ, ← ih]
    -- Only `b / 2 * 2 = b` is needed, which uses `2 ≠ 0`.
    have h2 : b / 2 * 2 = b := div_mul_cancel₀ b two_ne_zero
    linear_combination (2 ^ k * (ascPochhammer K k).eval (b / 2)) * h2

/-- `∏_{r<k} (x − 2r) = (−2)ᵏ (−x/2)ₖ`, the product of an arithmetic progression with step `−2`. -/
theorem prod_range_sub_two_mul {K : Type*} [Field K] [NeZero (2 : K)] (x : K) (k : ℕ) :
    ∏ r ∈ Finset.range k, (x - 2 * r) = (-2) ^ k * (ascPochhammer K k).eval (-x / 2) := by
  have h := Finset.prod_neg (s := Finset.range k) fun r : ℕ => 2 * (r : K) + -x
  rw [Finset.card_range] at h
  rw [neg_pow, mul_assoc, two_pow_mul_ascPochhammer_eval_div_two, ← h]
  exact Finset.prod_congr rfl fun r _ => by ring

/-- `∏_{l<k} ((x + 2l + 1)² − y²) = 4ᵏ ((x − y + 1)/2)ₖ ((x + y + 1)/2)ₖ`: each factor is
`(2l + x − y + 1) (2l + x + y + 1)`. This is the coefficient `a_k(x, y)` of the Lommel functions
(DLMF 11.9.4). -/
theorem prod_range_sq_sub_sq_eq_ascPochhammer_eval_mul {K : Type*} [Field K] [NeZero (2 : K)]
    (x y : K) (k : ℕ) :
    ∏ l ∈ Finset.range k, ((x + 2 * l + 1) ^ 2 - y ^ 2) =
      4 ^ k * (ascPochhammer K k).eval ((x - y + 1) / 2) *
        (ascPochhammer K k).eval ((x + y + 1) / 2) := by
  have h4 : (4 : K) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  calc ∏ l ∈ Finset.range k, ((x + 2 * l + 1) ^ 2 - y ^ 2)
      = (∏ l ∈ Finset.range k, (2 * (l : K) + (x - y + 1))) *
          ∏ l ∈ Finset.range k, (2 * (l : K) + (x + y + 1)) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun l _ => by ring
    _ = _ := by
        rw [← two_pow_mul_ascPochhammer_eval_div_two, ← two_pow_mul_ascPochhammer_eval_div_two, h4]
        ring

/-- Over a nontrivial ring, `(-1) ^ n` times the rising factorial of length `n` at `x - X` is
monic of degree `n`: it is the rising factorial at `X + 1 - x - n`. -/
theorem isMonicOfDegree_C_neg_one_pow_mul_ascPochhammer_eval_C_sub_X
    [Ring R] [Nontrivial R] (x : R) (n : ℕ) :
    (C ((-1) ^ n) * (ascPochhammer R[X] n).eval (C x - X)).IsMonicOfDegree n := by
  have h : C ((-1) ^ n) * (ascPochhammer R[X] n).eval (C x - X) =
      (ascPochhammer R[X] n).eval (X + C (1 - x - n)) := by
    rw [C_pow, C_neg, C_1, ← ascPochhammer_eval_neg_sub_add_one]
    congr 1
    simp only [C_sub, C_1, C_eq_natCast]
    abel
  rw [h]
  simpa using (isMonicOfDegree_X_add_one (1 - x - n)).ascPochhammer_eval one_ne_zero n

/-- Over a nontrivial ring, the rising factorial of length `n` at `y - X` has degree `n`. -/
@[simp]
theorem natDegree_ascPochhammer_eval_C_sub_X [Ring R] [Nontrivial R] (y : R) (n : ℕ) :
    ((ascPochhammer R[X] n).eval (C y - X)).natDegree = n := by
  have h := (isMonicOfDegree_C_neg_one_pow_mul_ascPochhammer_eval_C_sub_X y n).natDegree_eq
  rwa [natDegree_C_mul_of_isUnit (isUnit_neg_one.pow n)] at h

/-- Multiplication by the rising factorial at `y - X` shifts the top possible coefficient
by `n` and multiplies it by `(-1) ^ n`, even when the degree bound is not sharp. -/
theorem coeff_mul_ascPochhammer_eval_C_sub_X [Ring R] {p : R[X]} {m : ℕ}
    (hp : p.natDegree ≤ m) (y : R) (n : ℕ) :
    (p * (ascPochhammer R[X] n).eval (C y - X)).coeff (m + n) = p.coeff m * (-1) ^ n := by
  nontriviality R
  rw [coeff_mul_add_eq_of_natDegree_le hp (natDegree_ascPochhammer_eval_C_sub_X y n).le]
  have h := ((isMonicOfDegree_iff _ _).1
    (isMonicOfDegree_C_neg_one_pow_mul_ascPochhammer_eval_C_sub_X y n)).2
  rw [coeff_C_mul] at h
  exact congrArg (p.coeff m * ·) ((isUnit_neg_one.pow n).mul_right_inj.mp
    (h.trans (neg_one_pow_mul_neg_one_pow n).symm))

/-- The very-well-poised factor: `a (a/2 + 1)ₖ (a/2 + k)ₙ₋ₖ = (a/2)ₙ (a + 2k)`. -/
theorem mul_ascPochhammer_eval_half_add_one {K : Type*} [Field K] [NeZero (2 : K)] (a : K)
    {n k : ℕ} (hk : k ≤ n) :
    a * ((ascPochhammer K k).eval (a / 2 + 1) * (ascPochhammer K (n - k)).eval (a / 2 + k)) =
      (ascPochhammer K n).eval (a / 2) * (a + 2 * k) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b := ⟨a / 2, (mul_div_cancel₀ a two_ne_zero).symm⟩
  have h := (ascPochhammer_eval_succ k b).symm
  rw [mul_div_cancel_left₀ b two_ne_zero, TauCeti.ascPochhammer_eval_eq_mul_of_le b hk]
  linear_combination -(2 * (ascPochhammer K (n - k)).eval (b + k)) * h

end Ascending

section Lah

open Finset

variable {R : Type*} [Ring R]

/-- **The Lah expansion** of the rising factorial in the falling factorials, as polynomials:
`(X)ₙ = ∑_{k ≤ n} L(n, k) [X]ₖ`, where `(X)ₙ = X (X + 1) ⋯ (X + n - 1)` and
`[X]ₖ = X (X - 1) ⋯ (X - k + 1)` (DLMF 5.2.9). -/
theorem ascPochhammer_eq_sum_lah (n : ℕ) :
    ascPochhammer R n = ∑ k ∈ range (n + 1), (n.lah k : R[X]) * descPochhammer R k := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- `[X]ₖ (X + n) = [X]ₖ₊₁ + (n + k) [X]ₖ`.
    have hstep (k : ℕ) : descPochhammer R k * (X + (n : R[X])) =
        descPochhammer R (k + 1) + ((n + k : ℕ) : R[X]) * descPochhammer R k := by
      rw [descPochhammer_succ_right, Nat.cast_comm, ← mul_add]
      congr 1
      push_cast
      abel
    -- The boundary terms: `L(n, 0) n = 0` and `L(n, n + 1) = 0`.
    have h0 : n.lah 0 * n = 0 := by cases n <;> simp
    have hshift : ∑ k ∈ range (n + 1), ((n.lah k * (n + k) : ℕ) : R[X]) * descPochhammer R k =
        ∑ k ∈ range (n + 1), (((n + k + 1) * n.lah (k + 1) : ℕ) : R[X]) *
          descPochhammer R (k + 1) := by
      rw [sum_range_succ', sum_range_succ]
      simp only [add_zero, h0, Nat.lah_eq_zero_of_lt n.lt_succ_self, mul_zero, Nat.cast_zero,
        zero_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_comm (n.lah (k + 1)), add_assoc]
    calc ascPochhammer R (n + 1)
        = ∑ k ∈ range (n + 1), (n.lah k : R[X]) * (descPochhammer R k * (X + (n : R[X]))) := by
          rw [ascPochhammer_succ_right, ih, sum_mul]
          simp_rw [mul_assoc]
      _ = ∑ k ∈ range (n + 1), (n.lah k : R[X]) * descPochhammer R (k + 1) +
          ∑ k ∈ range (n + 1), ((n.lah k * (n + k) : ℕ) : R[X]) * descPochhammer R k := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun k _ => ?_
          rw [hstep, mul_add, Nat.cast_mul, mul_assoc]
      _ = ∑ k ∈ range (n + 1 + 1), ((n + 1).lah k : R[X]) * descPochhammer R k := by
          rw [hshift, ← sum_add_distrib, sum_range_succ' _ (n + 1)]
          simp only [Nat.lah_succ_zero, Nat.cast_zero, zero_mul, add_zero]
          refine sum_congr rfl fun k _ => ?_
          rw [Nat.lah_succ_succ, Nat.cast_add, add_mul (R := R[X])]
          exact add_comm _ _

/-- **The Lah expansion** of the rising factorial in the falling factorials:
`(x)ₙ = ∑_{k ≤ n} L(n, k) [x]ₖ`, where `(x)ₙ = x (x + 1) ⋯ (x + n - 1)` and
`[x]ₖ = x (x - 1) ⋯ (x - k + 1)` (DLMF 5.2.9). It is `TauCeti.ascPochhammer_eq_sum_lah`
evaluated at `x`. -/
theorem ascPochhammer_eval_eq_sum_lah (x : R) (n : ℕ) :
    (ascPochhammer R n).eval x =
      ∑ k ∈ range (n + 1), (n.lah k : R) * (descPochhammer R k).eval x := by
  simp only [ascPochhammer_eq_sum_lah, eval_finsetSum, eval_natCast_mul]

/-- **The Lah expansion** of the falling factorial in the rising factorials:
`[x]ₙ = ∑_{k ≤ n} (-1)^(n - k) L(n, k) (x)ₖ`, where `[x]ₙ = x (x - 1) ⋯ (x - n + 1)` and
`(x)ₖ = x (x + 1) ⋯ (x + k - 1)` (DLMF 5.2.9). -/
theorem descPochhammer_eval_eq_sum_lah (x : R) (n : ℕ) :
    (descPochhammer R n).eval x =
      ∑ k ∈ range (n + 1), (-1) ^ (n - k) * (n.lah k : R) * (ascPochhammer R k).eval x := by
  -- Two signs `(-1)ᵏ` cancel, since `(-1)ᵏ (-1)ᵏ = (-1)²ᵏ = 1`.
  have hsign (k : ℕ) (z : R) : (-1) ^ k * ((-1) ^ k * z) = z := by
    rw [← mul_assoc, ← pow_add, Even.neg_one_pow ⟨k, rfl⟩, one_mul]
  -- `[y]ₖ = (-1)ᵏ (-y)ₖ`, from `(-y)ₖ = (-1)ᵏ [y]ₖ`.
  have hdesc (k : ℕ) (y : R) :
      (descPochhammer R k).eval y = (-1) ^ k * (ascPochhammer R k).eval (-y) := by
    rw [ascPochhammer_eval_neg_eq_descPochhammer, hsign]
  rw [hdesc, ascPochhammer_eval_eq_sum_lah, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hkn
  rw [hdesc, neg_neg, Nat.add_sub_cancel, pow_add]
  simp only [mul_assoc, (Nat.cast_commute ((m + k).lah k) ((-1 : R) ^ k)).left_comm, hsign]

/-- **The Lah expansion** of the falling factorial in the rising factorials, as polynomials:
`[X]ₙ = ∑_{k ≤ n} (-1)^(n - k) L(n, k) (X)ₖ` (DLMF 5.2.9). It is
`TauCeti.descPochhammer_eval_eq_sum_lah` over the ring `R[X]`, evaluated at `X`. -/
theorem descPochhammer_eq_sum_lah (n : ℕ) :
    descPochhammer R n =
      ∑ k ∈ range (n + 1), (-1) ^ (n - k) * (n.lah k : R[X]) * ascPochhammer R k := by
  have h := descPochhammer_eval_eq_sum_lah (R := R[X]) X n
  simp_rw [← descPochhammer_map C, ← ascPochhammer_map C, eval_map, eval₂_C_X] at h
  exact h

end Lah

end TauCeti

namespace List

open Polynomial

/-- The reflection `(x)ⱼ (1 − m − x)ₘ₋ⱼ = (−1)^{m−j} (x)ₘ` for `j ≤ m`, multiplied over a list
`l` of parameters in a commutative ring. Adapted from `pochhammerProduct_reflect_mul` in
`DLMF/GeneralizedHypergeometric/Basic/SeriesProperties.lean` of B. Braams' lean-DLMF
(<https://github.com/bjbraams/lean-DLMF>, Apache-2.0). -/
theorem prod_map_ascPochhammer_eval_mul_prod_map_ascPochhammer_eval_one_sub_sub {R : Type*}
    [CommRing R] (l : List R) {m j : ℕ} (hj : j ≤ m) :
    (l.map fun x => (ascPochhammer R j).eval x).prod *
        (l.map fun x => (ascPochhammer R (m - j)).eval (1 - (m : R) - x)).prod =
      (-1) ^ ((m - j) * l.length) * (l.map fun x => (ascPochhammer R m).eval x).prod := by
  -- Apply the scalar reflection to each factor, then split off the constant sign.
  rw [← List.prod_map_mul]
  simp only [TauCeti.ascPochhammer_eval_mul_ascPochhammer_eval_one_sub_sub _ hj]
  rw [List.prod_map_mul, List.map_const', List.prod_replicate, ← pow_mul]

end List
