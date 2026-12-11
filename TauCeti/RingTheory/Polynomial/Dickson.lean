/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.RingTheory.Polynomial.Dickson
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Ring.GeomSum

/-!
# Evaluating Dickson polynomials

Dickson polynomials of the first kind express the power sums of two elements with prescribed
product: if `x * y = a`, then `(dickson 1 a n).eval (x + y) = x ^ n + y ^ n`.

The Eichler–Selberg weights `P_k(t, a)`, defined by
`∑_{k ≥ 2} P_k(t, a) x ^ (k - 2) = (1 - t x + a x²)⁻¹`, are the Dickson values
`(dickson 2 a (k - 2)).eval t`, so no new polynomial family is introduced for them. This file proves
the generating function and the closed forms the trace formula consumes. The central one is the
evaluation at a sum `x + y` with `x * y = a`: when `t` and `a` are the trace and determinant of a
`2 × 2` matrix with eigenvalues `x` and `y`, the weight `P_{n+2}(t, a)` is the trace of the matrix
on homogeneous polynomials of degree `n`.

## Main definitions

* `Polynomial.dicksonIter a t m x y`: `m` steps of the recurrence `E_{j+2} = t E_{j+1} - a E_j` of
  the values `E_j = (dickson 2 a j).eval t`, starting from `(x, y)`. Its definition is exposed, so
  importing modules can reduce it, for instance in kernel computations at integers.

## Main results

* `Polynomial.dickson_one_eval_add`: if `x * y = a`, then
  `(dickson 1 a n).eval (x + y) = x ^ n + y ^ n`.
* `Polynomial.natDegree_dickson_le`, `Polynomial.coeff_dickson_self`: `dickson k a n` has degree
  at most `n`, and for `n ≠ 0` its coefficient of `X ^ n` is `1`.
* `Polynomial.dickson_two_eval_add`: if `x * y = a`, then
  `(dickson 2 a n).eval (x + y) = ∑ i ∈ range (n + 1), x ^ i * y ^ (n - i)`.
* `Polynomial.dickson_two_eval_add_mul_sub`: if `x * y = a`, then
  `(dickson 2 a n).eval (x + y) * (x - y) = x ^ (n + 1) - y ^ (n + 1)`, the quotient formula with
  the division cleared.
* `Polynomial.dickson_two_sq_eval_two_mul`: `(dickson 2 (x ^ 2) n).eval (2 * x) = (n + 1) * x ^ n`,
  the repeated-root case `t² = 4 a`, where the quotient formula says nothing.
* `Polynomial.dickson_sq_mul_eval_mul`: for every kind `k`,
  `(dickson k (s ^ 2 * a) n).eval (s * t) = s ^ n * (dickson k a n).eval t`.
* `Polynomial.dickson_two_sq_eval_mul`:
  `(dickson 2 (s ^ 2) n).eval (s * t) = s ^ n * (Chebyshev.S R n).eval t`, the division-free form
  of `P_k(t, s²) = s ^ (k - 2) * U_{k-2}(t / (2 s))`.
* `Polynomial.mk_dickson_two_eval_mul_one_sub_add_eq_one`: the generating function
  `(∑ₙ (dickson 2 a n).eval t * Xⁿ) * (1 - t X + a X²) = 1`.
* `Polynomial.dickson_two_eval_zero_two_mul`, `Polynomial.dickson_eval_one_add_three`,
  `Polynomial.dickson_eval_neg_one_add_three`: the weights `P_{n+2}(t, 1)` at the traces
  `t = 0, 1, -1` of the elliptic elements of `SL(2, ℤ)`, which have periods `4`, `6` and `3` in `n`
  (`Polynomial.dickson_eval_one_six_mul_add`, `Polynomial.dickson_eval_neg_one_three_mul_add`).
  The periods at `t = ±1` hold for Dickson polynomials of every kind with parameter `1`.
* `Polynomial.dicksonIter_eval_dickson`, `Polynomial.dickson_two_eval_intCast`: `dicksonIter`
  computes the Dickson values, and at a natural number `a` and an integer `t` the value
  `(dickson 2 a m).eval t` is the image of the integer it computes.
* `Polynomial.X_pow_eq_dickson`: `X², …, X⁵` as combinations of the `dickson 2 e j`.

## References

* D. Zagier, *The Eichler–Selberg trace formula on `SL₂(ℤ)`*, appendix to S. Lang,
  *Introduction to Modular Forms*, Springer, 1976.
* A. Popa and D. Zagier, *An elementary proof of the Eichler–Selberg trace formula*,
  J. Reine Angew. Math. **762** (2020), 105–122, arXiv:1711.00327.
-/

public section

open Finset

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- **The Dickson polynomial of the first kind at `x + y` is the power sum `x ^ n + y ^ n`**, when
its parameter is `x * y`. This generalizes Mathlib's `dickson_one_one_eval_add_inv` from the
parameter one, using the same recurrence. -/
theorem dickson_one_eval_add {x y a : R} (h : x * y = a) (n : ℕ) :
    (dickson 1 a n).eval (x + y) = x ^ n + y ^ n := by
  subst h
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => simp
  | more n ih₀ ih₁ =>
    simp only [dickson_add_two, eval_sub, eval_mul, eval_X, eval_C, ih₀, ih₁]
    ring

/-- **The Dickson polynomial `dickson k a n` has degree at most `n`**, for every kind `k` and
parameter `a`. -/
theorem natDegree_dickson_le (k : ℕ) (a : R) : ∀ n : ℕ, (dickson k a n).natDegree ≤ n
  | 0 => by
    rw [dickson_zero]
    exact (natDegree_sub_le _ _).trans (by simp)
  | 1 => by simpa using natDegree_X_le
  | n + 2 => by
    rw [dickson_add_two]
    have h₁ := natDegree_dickson_le k a (n + 1)
    have h₀ := natDegree_dickson_le k a n
    have hX : (X : R[X]).natDegree ≤ 1 := natDegree_X_le
    refine (natDegree_sub_le_of_le natDegree_mul_le (natDegree_C_mul_le _ _)).trans ?_
    omega

/-- **The coefficient of `X ^ n` in `dickson k a n` is `1`** for `n ≠ 0`, for every kind `k` and
parameter `a`: together with `natDegree_dickson_le`, the Dickson polynomials of positive index
are monic of degree `n` over a nontrivial ring. -/
theorem coeff_dickson_self (k : ℕ) (a : R) {n : ℕ} (hn : n ≠ 0) : (dickson k a n).coeff n = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [dickson_add_two, coeff_sub, coeff_X_mul, ih, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt ((natDegree_dickson_le k a n).trans_lt (by omega)), mul_zero,
      sub_zero]

/-- **The Dickson polynomial of the second kind at `x + y` is the complete homogeneous symmetric
polynomial in `x` and `y`**, when its parameter is `x * y`.

When `x` and `y` are the eigenvalues of a `2 × 2` matrix, `x + y` and `x * y` are its trace and
determinant, and the right side is the trace of the matrix on homogeneous polynomials of degree
`n`; this is how the Eichler–Selberg weights enter as traces. The right side is the value of the
complete homogeneous symmetric polynomial `MvPolynomial.hsymm` at `![x, y]`, as computed by
`TauCeti.eval_hsymm_fin_two`. Compare `dickson_one_eval_add`, the first-kind analogue, where the
value is the power sum `x ^ n + y ^ n`. -/
theorem dickson_two_eval_add {x y a : R} (h : x * y = a) (n : ℕ) :
    (dickson 2 a n).eval (x + y) = ∑ i ∈ range (n + 1), x ^ i * y ^ (n - i) := by
  subst h
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => simp [sum_range_succ, add_comm]
  | more n ih₀ ih₁ =>
    -- peel the top term off each complete homogeneous sum, `hₘ₊₁ = x ^ (m + 1) + y * hₘ`
    simp only [dickson_add_two, eval_sub, eval_mul, eval_X, eval_C, ih₀, ih₁, Nat.add_sub_cancel,
      geom_sum₂_succ_eq x y (n := n + 1 + 1), geom_sum₂_succ_eq x y (n := n + 1)]
    ring

/-- **The Dickson value times `x - y` is `x ^ (n + 1) - y ^ (n + 1)`**, when `x * y = a`.

This is the quotient formula `P_k(t, a) = (x ^ (k - 1) - y ^ (k - 1)) / (x - y)` for the roots `x`,
`y` of `X² - t X + a`, stated multiplied out so that it holds in any commutative ring and at a
repeated root; for the value at a repeated root itself use `dickson_two_sq_eval_two_mul`, and for
the quotient itself, over a field at distinct roots, `dickson_two_eval_add_eq_div`. -/
theorem dickson_two_eval_add_mul_sub {x y a : R} (h : x * y = a) (n : ℕ) :
    (dickson 2 a n).eval (x + y) * (x - y) = x ^ (n + 1) - y ^ (n + 1) := by
  rw [dickson_two_eval_add h, ← geom_sum₂_mul, Nat.add_one_sub_one]

/-- **The quotient formula at distinct roots**: over a field, if `x * y = a` and `x ≠ y`, then
`(dickson 2 a n).eval (x + y) = (x ^ (n + 1) - y ^ (n + 1)) / (x - y)`. -/
theorem dickson_two_eval_add_eq_div {K : Type*} [Field K] {x y a : K} (h : x * y = a) (hxy : x ≠ y)
    (n : ℕ) : (dickson 2 a n).eval (x + y) = (x ^ (n + 1) - y ^ (n + 1)) / (x - y) :=
  eq_div_of_mul_eq (sub_ne_zero.mpr hxy) (dickson_two_eval_add_mul_sub h n)

/-- **At a repeated root the Dickson value is `(n + 1) * x ^ n`**: this is the value at `t = 2 * x`
with parameter `a = x ^ 2`, where `X² - t X + a = (X - x)²` has the repeated root `x`.

These are the `t² = 4 a` terms `P_k(2 x, x²) = (k - 1) * x ^ (k - 2)` of the Eichler–Selberg trace
formula, where `dickson_two_eval_add_mul_sub` degenerates to `0 = 0`. The other sign, `t = -2 * x`,
is the case `-x`, since `(-x) ^ 2 = x ^ 2`. -/
@[simp]
theorem dickson_two_sq_eval_two_mul (x : R) (n : ℕ) :
    (dickson 2 (x ^ 2) n).eval (2 * x) = (n + 1) * x ^ n := by
  rw [two_mul, dickson_two_eval_add (sq x).symm, ← Nat.cast_add_one]
  exact geom_sum₂_self x (n + 1)

/-- **The Dickson polynomials are homogeneous** of degree `n` when the parameter is given weight
two: for every kind `k`, scaling the argument by `s` and the parameter by `s ^ 2` scales the value
by `s ^ n`. -/
@[simp]
theorem dickson_sq_mul_eval_mul (k : ℕ) (s t a : R) (n : ℕ) :
    (dickson k (s ^ 2 * a) n).eval (s * t) = s ^ n * (dickson k a n).eval t := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp
  | more n ih₀ ih₁ =>
    simp only [dickson_add_two, eval_sub, eval_mul, eval_X, eval_C, ih₀, ih₁]
    ring

/-- **The Dickson polynomials have the parity of their index**, for every kind `k`: negating the
argument multiplies the value by `(-1) ^ n`. For even `n` the values at `t` and `-t` agree
(rewrite with `Even.neg_one_pow`), and for odd `n` they are opposite (`Odd.neg_one_pow`).

This is not a simp lemma, since it would rewrite the left side of the simp lemma
`dickson_eval_neg_one_three_mul_add`. -/
theorem dickson_eval_neg (k : ℕ) (a t : R) (n : ℕ) :
    (dickson k a n).eval (-t) = (-1) ^ n * (dickson k a n).eval t := by
  simpa using dickson_sq_mul_eval_mul k (-1 : R) t a n

/-- **The Dickson polynomial of the second kind with square parameter is a rescaled Chebyshev
polynomial**.

Since `Chebyshev.S R n` is `U_n(X / 2)`, this is the division-free form of the identity
`P_k(t, s²) = s ^ (k - 2) * U_{k-2}(t / (2 s))` relating the Eichler–Selberg weights to the
Chebyshev polynomials of the second kind; at `s = 1` it is Mathlib's
`dickson_two_one_eq_chebyshev_S` evaluated at `t`. For `Chebyshev.U` itself take `2 * t` for `t`:
`Chebyshev.S_comp_two_mul_X` and `eval_comp` turn `(Chebyshev.S R n).eval (2 * t)` into
`(Chebyshev.U R n).eval t` without inverting `2`. -/
@[simp]
theorem dickson_two_sq_eval_mul (s t : R) (n : ℕ) :
    (dickson 2 (s ^ 2) n).eval (s * t) = s ^ n * (Chebyshev.S R n).eval t := by
  rw [← mul_one (s ^ 2), dickson_sq_mul_eval_mul, dickson_two_one_eq_chebyshev_S]

/-- **The generating function of the Dickson values**:
`(∑ₙ (dickson 2 a n).eval t * Xⁿ) * (1 - t X + a X²) = 1` in `R⟦X⟧`.

This identifies the Eichler–Selberg weights with the Dickson values in any commutative ring, with
no inverse taken. Over a field, `PowerSeries.eq_inv_iff_mul_eq_one`
turns it into `PowerSeries.mk (fun n ↦ (dickson 2 a n).eval t) = (1 - C t * X + C a * X ^ 2)⁻¹`. -/
theorem mk_dickson_two_eval_mul_one_sub_add_eq_one (t a : R) :
    (PowerSeries.mk fun n ↦ (dickson 2 a n).eval t) *
      (1 - PowerSeries.C t * PowerSeries.X + PowerSeries.C a * PowerSeries.X ^ 2) = 1 := by
  simp only [mul_comm (PowerSeries.mk _), add_mul, sub_mul, one_mul, sq, mul_assoc]
  -- compare coefficients; at `X ^ (n + 2)` this is the recurrence `dickson_add_two`
  ext (_ | _ | n) <;> norm_num

/-! ### The weights at the traces `0` and `±1`

The elliptic elements `S = !![0, -1; 1, 0]`, `U = !![1, -1; 1, 0]` and `U² = !![0, -1; 1, -1]` of
`SL(2, ℤ)` have traces `0`, `1` and `-1`, so their traces on binary forms of degree `n` are the
weights `P_{n+2}(0, 1)`, `P_{n+2}(1, 1)` and `P_{n+2}(-1, 1)`. With parameter `1` the recurrence
makes these periodic in `n`; at `t = ±1` only the recurrence is used, so the periods hold for the
values `(dickson k 1 n).eval (±1)` of every kind `k`. -/

/-- `P_{2m+2}(0, a) = (-a) ^ m`. -/
@[simp]
theorem dickson_two_eval_zero_two_mul (a : R) (m : ℕ) :
    (dickson 2 a (2 * m)).eval 0 = (-a) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [mul_add, mul_one, dickson_add_two]
    simp [ih, pow_succ]
    ring

/-- With parameter `1`, the Dickson values at `1` change sign under `n ↦ n + 3`, for every kind
`k`; for `k = 2` this is `P_{n+5}(1, 1) = -P_{n+2}(1, 1)`. -/
theorem dickson_eval_one_add_three (k n : ℕ) :
    (dickson k (1 : R) (n + 3)).eval 1 = -(dickson k (1 : R) n).eval 1 := by
  simp only [dickson_add_two, eval_sub, eval_mul, eval_X, eval_C, one_mul]
  ring

/-- With parameter `1`, the Dickson values at `-1` are unchanged under `n ↦ n + 3`, for every kind
`k`; for `k = 2` this is `P_{n+5}(-1, 1) = P_{n+2}(-1, 1)`. -/
theorem dickson_eval_neg_one_add_three (k n : ℕ) :
    (dickson k (1 : R) (n + 3)).eval (-1) = (dickson k (1 : R) n).eval (-1) := by
  simp only [dickson_add_two, eval_sub, eval_mul, eval_X, eval_C, one_mul]
  ring

/-- With parameter `1`, the Dickson values at `1` have period `6` in the index, for every kind
`k`. -/
@[simp]
theorem dickson_eval_one_six_mul_add (k j r : ℕ) :
    (dickson k (1 : R) (6 * j + r)).eval 1 = (dickson k (1 : R) r).eval 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, add_right_comm, dickson_eval_one_add_three, dickson_eval_one_add_three,
      neg_neg, ih]

/-- With parameter `1`, the Dickson values at `-1` have period `3` in the index, for every kind
`k`. -/
@[simp]
theorem dickson_eval_neg_one_three_mul_add (k j r : ℕ) :
    (dickson k (1 : R) (3 * j + r)).eval (-1) = (dickson k (1 : R) r).eval (-1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, add_right_comm, dickson_eval_neg_one_add_three, ih]

/-! ### Evaluation by the recurrence -/

/-- `m` steps of the recurrence `E_{j+2} = t E_{j+1} - a E_j` of the Dickson values
`E_j = (dickson 2 a j).eval t`, from the pair `(x, y) = (E_j, E_{j+1})` to `E_{j+m}`
(`Polynomial.dicksonIter_eval_dickson`). It performs `m` recurrence steps, and its definition is
exposed, so importing modules can reduce it, for instance at integers
(`Polynomial.dickson_two_eval_intCast`). -/
@[expose] def dicksonIter (a t : R) : ℕ → R → R → R
  | 0, x, _ => x
  | m + 1, x, y => dicksonIter a t m y (t * y - a * x)

/-- `m` steps of `dicksonIter` from `(E_j, E_{j+1})` reach `E_{j+m}`, where
`E_j = (dickson 2 a j).eval t`. -/
theorem dicksonIter_eval_dickson (a t : R) (m j : ℕ) :
    dicksonIter a t m ((dickson 2 a j).eval t) ((dickson 2 a (j + 1)).eval t) =
      (dickson 2 a (j + m)).eval t := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    have h : t * (dickson 2 a (j + 1)).eval t - a * (dickson 2 a j).eval t =
        (dickson 2 a (j + 1 + 1)).eval t := by
      simp [dickson_add_two]
    rw [dicksonIter, h, ih, add_right_comm, add_assoc]

/-- The Dickson value `(dickson 2 a m).eval t` at a natural number `a` and an integer `t` is the
image of the integer that `dicksonIter` computes from `(E₀, E₁) = (1, t)`. -/
theorem dickson_two_eval_intCast (a : ℕ) (t : ℤ) (m : ℕ) :
    (dickson 2 (a : R) m).eval (t : R) = ((dicksonIter (a : ℤ) t m 1 t : ℤ) : R) := by
  have h := eval_intCast_map (Int.castRingHom R) (dickson 2 (a : ℤ) m) t
  have h₀ := dicksonIter_eval_dickson (a : ℤ) t m 0
  norm_num [map_dickson] at h h₀
  rw [h, h₀]

/-- `X², …, X⁵` as combinations of the Dickson polynomials `dickson 2 e j` of degree at most `5`,
inverting `dickson 2 e j = X ^ j - (j - 1) e X ^ (j - 2) + ⋯`. -/
theorem X_pow_eq_dickson (e : R) :
    (X : R[X]) ^ 2 = dickson 2 e 2 + C e ∧
      (X : R[X]) ^ 3 = dickson 2 e 3 + C (2 * e) * dickson 2 e 1 ∧
      (X : R[X]) ^ 4 = dickson 2 e 4 + C (3 * e) * dickson 2 e 2 + C (2 * e ^ 2) ∧
      (X : R[X]) ^ 5 =
        dickson 2 e 5 + C (4 * e) * dickson 2 e 3 + C (5 * e ^ 2) * dickson 2 e 1 := by
  simp only [dickson_add_two, zero_add, Nat.reduceAdd, dickson_one, dickson_zero, map_mul,
    map_pow, map_ofNat, Nat.cast_ofNat]
  refine ⟨by ring, by ring, by ring, by ring⟩

end Polynomial
