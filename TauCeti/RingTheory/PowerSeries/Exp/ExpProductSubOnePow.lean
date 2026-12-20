/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Exp.Product
import TauCeti.RingTheory.PowerSeries.Order

/-!
# Powers in the formal Baker--Campbell--Hausdorff logarithm

For elements `x` and `y` of an associative ℚ-algebra, write `u = exp(t x) * exp(t y) - 1`.
The series `u` has coefficients `TauCeti.BCH.expProductSubOneCoeff x y`.
The expansion of `log(1 + u)` uses the positive powers of `u`.
`TauCeti.BCH.expProductSubOnePowCoeff x y j n` is the coefficient of degree `n` in `u ^ (j + 1)`,
before multiplication by the logarithm weight. Each new power convolves the previous
coefficients with those of `u` on the right (`TauCeti.BCH.expProductSubOnePowCoeff_succ`).
Only `j < n` can contribute in degree `n` (`TauCeti.BCH.expProductSubOnePowCoeff_eq_zero_of_le`).
-/

public section

noncomputable section

namespace TauCeti.BCH

open Finset PowerSeries

variable {R : Type*} [Ring R] [Algebra ℚ R]

/-- The coefficient of `t ^ n` in `(exp(t x) * exp(t y) - 1) ^ (j + 1)`. -/
def expProductSubOnePowCoeff (x y : R) (j n : ℕ) : R :=
  coeff n (PowerSeries.mk (expProductSubOneCoeff x y) ^ (j + 1))

/-- The formal power defining the coefficients in the logarithm expansion. -/
theorem expProductSubOnePowCoeff_def (x y : R) (j n : ℕ) :
    expProductSubOnePowCoeff x y j n =
      coeff n (PowerSeries.mk (expProductSubOneCoeff x y) ^ (j + 1)) := (rfl)

/-- Index zero gives the coefficients of the product minus one. -/
@[simp]
theorem expProductSubOnePowCoeff_zero (x y : R) (n : ℕ) :
    expProductSubOnePowCoeff x y 0 n = expProductSubOneCoeff x y n := by
  simp [expProductSubOnePowCoeff_def]

/-- Each successive power is a convolution with the product minus one on the right.
Its zero constant coefficient removes the term with `k = n`. -/
theorem expProductSubOnePowCoeff_succ (x y : R) (j n : ℕ) :
    expProductSubOnePowCoeff x y (j + 1) n =
      ∑ k ∈ range n, expProductSubOnePowCoeff x y j k * expProductSubOneCoeff x y (n - k) := by
  rw [expProductSubOnePowCoeff_def, pow_succ, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
  simp [expProductSubOnePowCoeff_def]

/-- At the origin every coefficient of every positive power vanishes. -/
@[simp]
theorem expProductSubOnePowCoeff_zero_zero (j n : ℕ) :
    expProductSubOnePowCoeff (0 : R) 0 j n = 0 := by
  cases j <;> simp [expProductSubOnePowCoeff_succ]

/-- A positive power has no terms below its exponent. -/
@[simp]
theorem expProductSubOnePowCoeff_eq_zero_of_le (x y : R) {j n : ℕ} (h : n ≤ j) :
    expProductSubOnePowCoeff x y j n = 0 := by
  rw [expProductSubOnePowCoeff_def]
  exact coeff_pow_eq_zero_of_lt (by simp) (Nat.lt_succ_of_le h)

end TauCeti.BCH
