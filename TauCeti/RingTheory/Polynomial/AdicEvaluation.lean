/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Basic

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Adic contraction of polynomial evaluation

When the derivative evaluates into an ideal at a point, polynomial evaluation improves the
adic precision of an approximation to that point by one. This applies in particular to
polynomials whose reduction is a power monomial with exponent zero in the quotient. Iterating
evaluation gains one power of the ideal at each step along such an orbit.
-/

public section

namespace Polynomial

/-- If a coefficient map sends a polynomial to `X ^ q`, it sends its values to `q`-th powers. -/
theorem map_eval_of_map_eq_X_pow {R S : Type*} [Semiring R] [Semiring S]
    {P : R[X]} {g : R →+* S} {q : ℕ} (hP : P.map g = X ^ q) (x : R) :
    g (P.eval x) = g x ^ q := by
  rw [← eval_map_apply, hP, eval_X_pow]

/-- If `P` reduces to `X ^ q` and `q` vanishes modulo `I`, all derivative values lie in `I`. -/
theorem derivative_eval_mem_of_map_eq_X_pow {R : Type*} [Ring R] {P : R[X]}
    {I : Ideal R} [I.IsTwoSided] {q : ℕ}
    (hq : (q : R) ∈ I) (hP : P.map (Ideal.Quotient.mk I) = X ^ q) (y : R) :
    P.derivative.eval y ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← eval_map_apply, ← derivative_map, hP, derivative_X_pow]
  have hq' : (q : R ⧸ I) = 0 := by
    simpa only [map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr hq
  simp [hq']

variable {R : Type*} [CommRing R]

/-- Evaluation at a polynomial improves any positive-order congruence with `y` by one power of `I`
if the derivative at `y` belongs to `I`. -/
theorem eval_sub_eval_mem_pow_succ (P : R[X]) {I : Ideal R} {x y : R} {n : ℕ}
    (hn : n ≠ 0) (hderiv : P.derivative.eval y ∈ I) (h : x - y ∈ I ^ n) :
    P.eval x - P.eval y ∈ I ^ (n + 1) := by
  let r := Ideal.Quotient.mk (I ^ (n + 1))
  have hsq : r (x - y) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_le_pow_right (show n + 1 ≤ n * 2 by omega) (by
      rw [pow_mul]
      exact Ideal.pow_mem_pow h 2)
  have hlin : r (P.derivative.eval y * (x - y)) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, pow_succ']
    exact Ideal.mul_mem_mul hderiv h
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem (P.eval x) (P.eval y)).mp
  have he := (P.map r).eval_add_of_sq_eq_zero (r y) (r (x - y)) hsq
  simpa only [← map_add, add_sub_cancel, derivative_map, eval_map_apply, ← map_mul, hlin,
    add_zero] using he

/-- After `m` iterations, points congruent modulo `I` agree modulo `I ^ (m + 1)` if the
derivative evaluates into `I` at each of the first `m` points of the orbit of `y`. -/
theorem iterate_eval_sub_eval_mem_pow_succ (P : R[X]) {I : Ideal R} {x y : R}
    (h : x - y ∈ I) (m : ℕ) (hderiv : ∀ k < m, P.derivative.eval ((P.eval)^[k] y) ∈ I) :
    (P.eval)^[m] x - (P.eval)^[m] y ∈ I ^ (m + 1) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact P.eval_sub_eval_mem_pow_succ m.succ_ne_zero (hderiv m (Nat.lt_succ_self m))
      (ih fun k hk ↦ hderiv k (Nat.lt_succ_of_lt hk))

end Polynomial
