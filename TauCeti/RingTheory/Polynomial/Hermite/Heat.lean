/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Hermite.Derivative
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Nat.Choose.Sum

/-!
# Hermite polynomials with a variance parameter

`hermiteHeat n t` is the probabilists' Hermite polynomial with variance parameter `t`.
At `t = 1` it agrees with Mathlib's `Polynomial.hermite`; at `t = 0` it is `X ^ n`.
The lowering identity, three-term recursion, differential equation, scaling identity and
addition formula are algebraic and hold over any commutative ring.

The addition formula `eval_hermiteHeat_add_add`,
`Hₙ(x + y; s + t) = ∑_{m ≤ n} (n choose m) H_{n-m}(x; s) Hₘ(y; t)`, says that the family is of
binomial type in the pair (point, variance). It is the algebraic content of the fact that for
independent centred Gaussians `X` and `Y` the Hermite functionals of `X + Y` split into those of
`X` and `Y`. Its unit-variance, zero-variance case is the Appell identity
`TauCeti.aeval_hermite_add` of Mathlib's Hermite polynomials. Its case `y = 0` changes the variance
at a fixed point: `eval_hermiteHeat_eq_sum_add` expands `Hₙ(x; s)` in the `H_{n-2r}(x; s + t)`, with
the values at the origin `eval_zero_hermiteHeat_two_mul` as coefficients. Together the two formulas
express binomial sums of products of Hermite polynomials in two variables through Hermite
polynomials of a linear combination of the variables (`sum_choose_mul_eval_hermiteHeat_mul`).

Over the reals these polynomials solve the backward heat equation; the analytic statements
are in `TauCeti.Analysis.SpecialFunctions.Hermite.Heat`. They give the space-time
polynomials used in Itô representations of Hermite functionals of Brownian increments.

The lowering-identity argument follows `Polynomial.derivative_hermite_add_one`.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.4, for the Brownian martingale representation argument.
-/

public section

noncomputable section

open Polynomial

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- The space-time probabilists' Hermite polynomial, with variance parameter `t`.
The definition is polynomial and requires no positivity or invertibility of `t`. -/
def hermiteHeat : ℕ → R → R[X]
  | 0, _ => 1
  | n + 1, t => X * hermiteHeat n t - C t * derivative (hermiteHeat n t)

/-- The degree-zero space-time Hermite polynomial is constant one. -/
@[simp]
theorem hermiteHeat_zero (t : R) : hermiteHeat 0 t = 1 := (rfl)

/-- Raising recursion for the space-time Hermite polynomials. -/
theorem hermiteHeat_succ (n : ℕ) (t : R) :
    hermiteHeat (n + 1) t = X * hermiteHeat n t - C t * derivative (hermiteHeat n t) := (rfl)

/-- The degree-one space-time Hermite polynomial is the spatial coordinate. -/
@[simp]
theorem hermiteHeat_one (t : R) : hermiteHeat 1 t = X := by
  simp [hermiteHeat_succ]

/-- Spatial differentiation lowers a positive index by one. -/
theorem derivative_hermiteHeat_succ (n : ℕ) (t : R) :
    derivative (hermiteHeat (n + 1) t) = C (n + 1 : R) * hermiteHeat n t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hermiteHeat_succ (n + 1), derivative_sub, derivative_mul, derivative_C_mul, ih,
      derivative_C_mul, hermiteHeat_succ n]
    simp only [derivative_X, Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

/-- Spatial differentiation lowers the index, with the constant case included. -/
@[simp]
theorem derivative_hermiteHeat (n : ℕ) (t : R) :
    derivative (hermiteHeat n t) = C (n : R) * hermiteHeat (n - 1) t := by
  cases n with
  | zero => simp
  | succ n => simpa using derivative_hermiteHeat_succ n t

/-- The `k`-th spatial derivative lowers the index by `k` and multiplies by the descending
factorial. For `k > n` both sides vanish. -/
@[simp]
theorem iterate_derivative_hermiteHeat (n k : ℕ) (t : R) :
    derivative^[k] (hermiteHeat n t) = C (n.descFactorial k : R) * hermiteHeat (n - k) t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_hermiteHeat,
      Nat.descFactorial_succ, Nat.cast_mul, map_mul, Nat.sub_sub]
    ring

/-- Changing coefficient rings commutes with the variance-parameter Hermite family. -/
@[simp]
theorem map_hermiteHeat {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) (t : R) :
    (hermiteHeat n t).map f = hermiteHeat n (f t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [hermiteHeat_succ, Polynomial.map_sub, Polynomial.map_mul, map_X, map_C,
      ← Polynomial.derivative_map, ih]

private theorem monic_degree_hermiteHeat [Nontrivial R] (n : ℕ) (t : R) :
    (hermiteHeat n t).Monic ∧ (hermiteHeat n t).degree = n := by
  induction n with
  | zero => simp [monic_one]
  | succ n ih =>
    have hdeg : (C t * derivative (hermiteHeat n t)).degree < (X * hermiteHeat n t).degree := by
      have hle : (C t * derivative (hermiteHeat n t)).degree ≤ (n : WithBot ℕ) := by
        simpa only [zero_add] using (degree_mul_le (C t) _).trans
          (add_le_add degree_C_le (degree_derivative_le.trans ih.2.le))
      apply lt_of_le_of_lt hle
      rw [mul_comm X, degree_mul_X, ih.2]
      exact_mod_cast Nat.lt_succ_self n
    rw [hermiteHeat_succ]
    exact ⟨(monic_X.mul ih.1).sub_of_left hdeg,
      by rw [degree_sub_eq_left_of_degree_lt hdeg, mul_comm X, degree_mul_X, ih.2]; simp⟩

/-- Every variance-parameter Hermite polynomial is monic. -/
theorem monic_hermiteHeat (n : ℕ) (t : R) : (hermiteHeat n t).Monic := by
  nontriviality R
  exact (monic_degree_hermiteHeat n t).1

/-- The degree of the `n`-th variance-parameter Hermite polynomial is `n`. -/
@[simp]
theorem degree_hermiteHeat [Nontrivial R] (n : ℕ) (t : R) :
    (hermiteHeat n t).degree = n :=
  (monic_degree_hermiteHeat n t).2

/-- The natural degree of the `n`-th variance-parameter Hermite polynomial is `n`. -/
@[simp]
theorem natDegree_hermiteHeat [Nontrivial R] (n : ℕ) (t : R) :
    (hermiteHeat n t).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_hermiteHeat n t)

/-- The three-term recursion, with no spatial derivatives on its right side. -/
theorem hermiteHeat_add_two (n : ℕ) (t : R) :
    hermiteHeat (n + 2) t =
      X * hermiteHeat (n + 1) t - C (t * (n + 1 : R)) * hermiteHeat n t := by
  rw [hermiteHeat_succ (n + 1), derivative_hermiteHeat_succ, map_mul]
  ring

/-- The degree-two space-time Hermite polynomial is `X² - t`. -/
theorem hermiteHeat_two (t : R) : hermiteHeat 2 t = X ^ 2 - C t := by
  simp [hermiteHeat_add_two, pow_two]

/-- At zero variance the space-time Hermite polynomials are monomials. -/
@[simp]
theorem hermiteHeat_zero_right (n : ℕ) : hermiteHeat n (0 : R) = X ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [hermiteHeat_succ, ih, pow_succ, mul_comm]

/-- At unit variance this family agrees with Mathlib's Hermite polynomials. -/
theorem hermiteHeat_one_right (n : ℕ) :
    hermiteHeat n (1 : R) = (Polynomial.hermite n).map (Int.castRingHom R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hermiteHeat_succ, ih, Polynomial.hermite_succ]
    simp [Polynomial.derivative_map]

/-- The parameterized Hermite differential equation. -/
theorem hermiteHeat_ode (n : ℕ) (t : R) :
    C t * derivative (derivative (hermiteHeat n t)) - X * derivative (hermiteHeat n t) +
      C (n : R) * hermiteHeat n t = 0 := by
  have h := derivative_hermiteHeat_succ n t
  rw [hermiteHeat_succ, derivative_sub, derivative_mul, derivative_C_mul] at h
  simp only [derivative_X, one_mul, map_add, map_one] at h
  linear_combination -h

/-- Scaling variance and the polynomial variable commutes with the Hermite family.
No invertibility of the scale factor is required. -/
theorem hermiteHeat_sq_mul_comp (n : ℕ) (a t : R) :
    (hermiteHeat n (a ^ 2 * t)).comp (C a * X) = C (a ^ n) * hermiteHeat n t := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih ih' =>
    rw [hermiteHeat_add_two, sub_comp, mul_comp, X_comp, mul_comp, C_comp, ih, ih',
      hermiteHeat_add_two]
    simp only [pow_add, pow_one, map_mul, map_pow]
    ring

/-- Scaling the variance and spatial coordinate recovers the native probabilists' Hermite
polynomial. The formula requires no invertibility of the scale factor. -/
theorem eval_hermiteHeat_sq_mul (n : ℕ) (a x : R) :
    (hermiteHeat n (a ^ 2)).eval (a * x) =
      a ^ n * Polynomial.aeval x (Polynomial.hermite n) := by
  have h := congrArg (fun p : R[X] ↦ p.eval x) (hermiteHeat_sq_mul_comp n a 1)
  simpa [eval_comp, hermiteHeat_one_right, ← algebraMap_int_eq, eval_map_algebraMap] using h

/-- Evaluated form of `hermiteHeat_sq_mul_comp`: `Hₙ(a x; a² t) = aⁿ Hₙ(x; t)`. -/
theorem eval_hermiteHeat_sq_mul_mul (n : ℕ) (a t x : R) :
    (hermiteHeat n (a ^ 2 * t)).eval (a * x) = a ^ n * (hermiteHeat n t).eval x := by
  simpa [eval_comp] using congrArg (fun p : R[X] ↦ p.eval x) (hermiteHeat_sq_mul_comp n a t)

/-! ### The addition formula -/

section Addition

open Finset

/-- The binomial convolution `∑_{i + j = n} (n choose i) aᵢ bⱼ` of two sequences. -/
private def binomialConv (a b : ℕ → R) (n : ℕ) : R :=
  ∑ ij ∈ antidiagonal n, (n.choose ij.1 : R) * (a ij.1 * b ij.2)

private theorem binomialConv_comm (a b : ℕ → R) (n : ℕ) :
    binomialConv a b n = binomialConv b a n := by
  rw [binomialConv, ← Nat.sum_antidiagonal_swap, binomialConv]
  refine sum_congr rfl fun ij hij => ?_
  rw [mem_antidiagonal] at hij
  rw [Prod.fst_swap, Prod.snd_swap, Nat.choose_symm_of_eq_add hij.symm, mul_comm (a _)]

/-- Half of the Pascal splitting of `binomialConv a b (n + 1)`: raising the index of `a` through
its recursion `a_{k+1} = x aₖ - s k a_{k-1}`. -/
private theorem sum_choose_mul_succ (a b : ℕ → R) {x s : R}
    (ha : ∀ k : ℕ, a (k + 1) = x * a k - s * (k * a (k - 1))) (n : ℕ) :
    ∑ ij ∈ antidiagonal n, (n.choose ij.2 : R) * (a (ij.1 + 1) * b ij.2) =
      x * binomialConv a b n - s * (n * binomialConv a b (n - 1)) := by
  -- The lowering term is `n` times the convolution of order `n - 1`.
  have hlow : ∑ ij ∈ antidiagonal n, (n.choose ij.1 : R) * (ij.1 * a (ij.1 - 1) * b ij.2) =
      n * binomialConv a b (n - 1) := by
    cases n with
    | zero => simp
    | succ N =>
      have h := sum_antidiagonal_choose_succ_nsmul_nsmul (fun i j => a (i - 1) * b j) N
      simp only [nsmul_eq_mul, add_tsub_cancel_right] at h
      rw [binomialConv, add_tsub_cancel_right, ← h]
      exact sum_congr rfl fun ij _ => by ring
  rw [binomialConv, mul_sum, ← hlow, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun ij hij => ?_
  rw [mem_antidiagonal] at hij
  rw [← Nat.choose_symm_of_eq_add hij.symm, ha]
  ring

/-- The binomial convolution of two solutions of the Hermite recursions with parameters `(x, s)`
and `(y, t)` solves the Hermite recursion with parameters `(x + y, s + t)`. -/
private theorem binomialConv_succ (a b : ℕ → R) {x y s t : R}
    (ha : ∀ k : ℕ, a (k + 1) = x * a k - s * (k * a (k - 1)))
    (hb : ∀ k : ℕ, b (k + 1) = y * b k - t * (k * b (k - 1))) (n : ℕ) :
    binomialConv a b (n + 1) =
      (x + y) * binomialConv a b n - (s + t) * (n * binomialConv a b (n - 1)) := by
  have hswap : ∑ ij ∈ antidiagonal n, (n.choose ij.1 : R) * (a ij.1 * b (ij.2 + 1)) =
      ∑ ij ∈ antidiagonal n, (n.choose ij.2 : R) * (b (ij.1 + 1) * a ij.2) := by
    rw [← Nat.sum_antidiagonal_swap]
    exact sum_congr rfl fun ij _ => by rw [Prod.fst_swap, Prod.snd_swap, mul_comm (a _)]
  rw [binomialConv, sum_antidiagonal_choose_succ_mul (fun i j => a i * b j) n, hswap,
    sum_choose_mul_succ b a hb, sum_choose_mul_succ a b ha, binomialConv_comm b a,
    binomialConv_comm b a]
  ring

/-- **Addition formula for the variance-parameter Hermite polynomials.**
`Hₙ(x + y; s + t) = ∑_{m ≤ n} (n choose m) H_{n-m}(x; s) Hₘ(y; t)`. At `s + t = 1` with `s = c²`,
`t = d²` it is the rotation formula `Polynomial.hermite_aeval_mul_add_mul` written
homogeneously, and at `s = t = 0` it is the binomial theorem. -/
theorem eval_hermiteHeat_add_add (n : ℕ) (s t x y : R) :
    (hermiteHeat n (s + t)).eval (x + y) =
      ∑ m ∈ range (n + 1), (n.choose m : R) * (hermiteHeat (n - m) s).eval x *
        (hermiteHeat m t).eval y := by
  -- The raising recursion at a point, `H_{k+1}(z; r) = z Hₖ(z; r) - r k H_{k-1}(z; r)`.
  have hrec (k : ℕ) (r z : R) : (hermiteHeat (k + 1) r).eval z =
      z * (hermiteHeat k r).eval z - r * (k * (hermiteHeat (k - 1) r).eval z) := by
    simp [hermiteHeat_succ]
  set a : ℕ → R := fun k => (hermiteHeat k s).eval x
  set b : ℕ → R := fun k => (hermiteHeat k t).eval y
  have key : (hermiteHeat n (s + t)).eval (x + y) = binomialConv a b n := by
    induction n using Nat.twoStepInduction with
    | zero => simp [binomialConv, a, b]
    | one => simp [binomialConv, a, b, Nat.antidiagonal_succ]; ring
    | more n ih₀ ih₁ =>
      have h := binomialConv_succ a b (fun k => hrec k s x)
        (fun k => hrec k t y) (n + 1)
      rw [add_tsub_cancel_right] at h
      rw [hrec, ih₁, add_tsub_cancel_right, ih₀]
      exact h.symm
  rw [key, binomialConv_comm, binomialConv,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (n.choose i : R) * (b i * a j))]
  exact sum_congr rfl fun m _ => by ring

/-- **Appell identity** for the probabilists' Hermite polynomials:
`Hₙ(a + b) = ∑_{m ≤ n} (n choose m) H_{n-m}(a) bᵐ`. It is the unit-variance and zero-variance
case of the addition formula `TauCeti.eval_hermiteHeat_add_add`. -/
theorem aeval_hermite_add (n : ℕ) (a b : R) :
    aeval (a + b) (hermite n) =
      ∑ m ∈ range (n + 1), (n.choose m : R) * aeval a (hermite (n - m)) * b ^ m := by
  have h := eval_hermiteHeat_add_add n (1 : R) 0 a b
  simpa only [add_zero, hermiteHeat_one_right, hermiteHeat_zero_right, eval_pow, eval_X,
    ← algebraMap_int_eq, eval_map_algebraMap] using h

end Addition

/-! ### Change of variance -/

section ChangeOfVariance

open Finset
open scoped Nat

/-- The variance-parameter Hermite polynomials of odd order vanish at the origin. -/
@[simp]
theorem eval_zero_hermiteHeat_two_mul_add_one (n : ℕ) (t : R) :
    (hermiteHeat (2 * n + 1) t).eval 0 = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, hermiteHeat_add_two]
    simp [ih]

/-- At the origin the variance-parameter Hermite polynomial of order `2 n` has the value
`(-t)ⁿ (2 n - 1)‼`. -/
@[simp]
theorem eval_zero_hermiteHeat_two_mul (n : ℕ) (t : R) :
    (hermiteHeat (2 * n) t).eval 0 = (-t) ^ n * ((2 * n - 1)‼ : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mul_add_one, hermiteHeat_add_two, show 2 * n + 2 - 1 = 2 * n + 1 by omega,
      Nat.doubleFactorial_add_one]
    simp [ih, pow_succ]
    ring

/-- **Change of variance.**
`Hₙ(x; s) = ∑_{2 r ≤ n} (n choose 2 r) (2 r - 1)‼ tʳ H_{n - 2 r}(x; s + t)`. At `s = 0`, `t = 1` it
expands the monomial `xⁿ` in Hermite polynomials. -/
theorem eval_hermiteHeat_eq_sum_add (n : ℕ) (s t x : R) :
    (hermiteHeat n s).eval x = ∑ r ∈ range (n / 2 + 1),
      ((n.choose (2 * r) * (2 * r - 1)‼ : ℕ) : R) * t ^ r *
        (hermiteHeat (n - 2 * r) (s + t)).eval x := by
  -- The addition formula at `x + 0` with variances `s + t` and `-t`; only even orders survive.
  have h := eval_hermiteHeat_add_add n (s + t) (-t) x 0
  rw [add_neg_cancel_right, add_zero] at h
  rw [h]
  symm
  refine sum_of_injOn (2 * ·) (fun _ _ _ _ h ↦ by simpa using h)
    (fun r hr ↦ by simp at hr ⊢; omega) (fun m hm hm' ↦ ?_) (fun r _ ↦ ?_)
  · obtain ⟨k, rfl | rfl⟩ := m.even_or_odd'
    · exact (hm' ⟨k, by simp at hm ⊢; omega, rfl⟩).elim
    · rw [eval_zero_hermiteHeat_two_mul_add_one, mul_zero]
  · rw [eval_zero_hermiteHeat_two_mul, neg_neg]
    push_cast
    ring

/-- **Binomial sums of products of Hermite polynomials.** For every `c`, the sum
`∑_{j ≤ n} (n choose j) sʲ Hⱼ(x; u) H_{n-j}(y; v)` equals
`∑_{2 r ≤ n} (n choose 2 r) (2 r - 1)‼ (2 s c)ʳ H_{n - 2 r}(s x + y; s² u + 2 s c + v)`. If `x` and
`y` are values of jointly Gaussian variables with variances `u`, `v` and covariance `c`, then
`s² u + 2 s c + v` is the variance of the linear combination `s x + y`. -/
theorem sum_choose_mul_eval_hermiteHeat_mul (n : ℕ) (s u v c x y : R) :
    ∑ j ∈ range (n + 1), n.choose j * s ^ j *
        ((hermiteHeat j u).eval x * (hermiteHeat (n - j) v).eval y) =
      ∑ r ∈ range (n / 2 + 1), ((n.choose (2 * r) * (2 * r - 1)‼ : ℕ) : R) * (2 * s * c) ^ r *
        (hermiteHeat (n - 2 * r) (s ^ 2 * u + 2 * s * c + v)).eval (s * x + y) := by
  rw [show s ^ 2 * u + 2 * s * c + v = v + s ^ 2 * u + 2 * s * c by ring, add_comm (s * x),
    ← eval_hermiteHeat_eq_sum_add, eval_hermiteHeat_add_add]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [eval_hermiteHeat_sq_mul_mul]
  ring

end ChangeOfVariance

end TauCeti
