/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Ideal.Operations

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Adic contraction of polynomial evaluation

When the derivative evaluates into an ideal at a point, polynomial evaluation improves the
adic precision of an approximation to that point by one. This applies in particular to
polynomials whose reduction is a Frobenius power.
-/

public section

namespace Polynomial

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

end Polynomial
