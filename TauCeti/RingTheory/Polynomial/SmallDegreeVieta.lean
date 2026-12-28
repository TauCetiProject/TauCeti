/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta

/-!
# Vieta's formulas for monic quadratics

Mathlib states Vieta's formulas for the general quadratic `C a * X ^ 2 + C b * X + C c`
(`Polynomial.roots_quadratic_eq_pair_iff_of_ne_zero`). This file states them for the monic
quadratic `X ^ 2 - C b * X + C c`, whose coefficients are the sum and the product of its roots.

## Main statements

* `Polynomial.roots_X_sq_sub_C_mul_X_add_C_eq_pair_iff`: over a domain, the roots of
  `X ^ 2 - C b * X + C c` are `x` and `y` if and only if `b = x + y` and `c = x * y`.
-/

public section

namespace Polynomial

/-- **Vieta's formulas for a monic quadratic**: over a domain, the roots of `X ^ 2 - b X + c`,
with multiplicity, are `x` and `y` if and only if `b = x + y` and `c = x * y`. -/
theorem roots_X_sq_sub_C_mul_X_add_C_eq_pair_iff {R : Type*} [CommRing R] [IsDomain R]
    {b c x y : R} : (X ^ 2 - C b * X + C c).roots = {x, y} ↔ b = x + y ∧ c = x * y := by
  rw [show (X ^ 2 - C b * X + C c : R[X]) = C 1 * X ^ 2 + C (-b) * X + C c by simp [sub_eq_add_neg],
    roots_quadratic_eq_pair_iff_of_ne_zero one_ne_zero, neg_one_mul, neg_inj, one_mul]

end Polynomial
