/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Associative
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Order

/-!
# Formal coefficients of a product of exponentials

The formal logarithm in the Baker--Campbell--Hausdorff series is expanded in powers of
`exp(t x) * exp(t y) - 1`. For elements of an associative ℚ-algebra,
`TauCeti.BCH.expProductSubOneCoeff` gives the coefficients of this difference. The constant
term vanishes and the linear coefficient is `x + y`. In each positive degree the coefficient
is a sum of products of divided powers (`TauCeti.Associative.dividedPower`), with the power
of `x` always on the left. If `x` and `y` commute, these coefficients are the divided powers
of `x + y`. In particular, if either input is zero, they are the divided powers of the other.

Write `u = exp(t x) * exp(t y) - 1`. In the expansion of `log(1 + u)`,
`TauCeti.BCH.expProductSubOneSuccPowCoeff x y j n` gives the degree-`n` coefficient of
`u ^ (j + 1)` before multiplication by the logarithm weight. Each successive power convolves
the previous coefficients with those of `u` on the right
(`TauCeti.BCH.expProductSubOneSuccPowCoeff_succ`). Only indices `j < n` can contribute in
degree `n` (`TauCeti.BCH.expProductSubOneSuccPowCoeff_eq_zero_of_le`).
-/

public section

noncomputable section

namespace TauCeti.BCH

open Associative Finset

variable {R : Type*} [Ring R] [Algebra ℚ R]

/-- The coefficient of `t ^ n` in the formal series `exp(t x) * exp(t y) - 1`. -/
def expProductSubOneCoeff (x y : R) (n : ℕ) : R :=
  PowerSeries.coeff n (PowerSeries.mk (dividedPower · x) * PowerSeries.mk (dividedPower · y) - 1)

/-- The formal power series defining the coefficients of the product minus one. -/
theorem expProductSubOneCoeff_def (x y : R) (n : ℕ) :
    expProductSubOneCoeff x y n =
      PowerSeries.coeff n
        (PowerSeries.mk (dividedPower · x) * PowerSeries.mk (dividedPower · y) - 1) := (rfl)

/-- The constant coefficient vanishes. -/
@[simp]
theorem expProductSubOneCoeff_zero (x y : R) : expProductSubOneCoeff x y 0 = 0 := by
  simp [expProductSubOneCoeff_def]

/-- In positive degrees the coefficient is the sum of ordered products of divided powers. -/
theorem expProductSubOneCoeff_of_ne_zero (x y : R) {n : ℕ} (hn : n ≠ 0) :
    expProductSubOneCoeff x y n =
      ∑ ij ∈ antidiagonal n, dividedPower ij.1 x * dividedPower ij.2 y := by
  simp [expProductSubOneCoeff_def, PowerSeries.coeff_mul, hn]

/-- The linear coefficient is the sum of the two inputs. -/
@[simp]
theorem expProductSubOneCoeff_one (x y : R) : expProductSubOneCoeff x y 1 = x + y := by
  rw [expProductSubOneCoeff_of_ne_zero x y one_ne_zero]
  simp [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ_comm]

/-- For commuting inputs, each positive-degree coefficient is the divided power of their sum. -/
theorem _root_.Commute.expProductSubOneCoeff {x y : R} {n : ℕ} (hxy : Commute x y) (hn : n ≠ 0) :
    expProductSubOneCoeff x y n = dividedPower n (x + y) := by
  rw [expProductSubOneCoeff_of_ne_zero x y hn, dividedPower_add hxy]

/-- With zero left input, each positive degree gives the corresponding divided power of `y`. -/
@[simp]
theorem expProductSubOneCoeff_zero_left (y : R) {n : ℕ} (hn : n ≠ 0) :
    expProductSubOneCoeff 0 y n = dividedPower n y := by
  rw [(Commute.zero_left y).expProductSubOneCoeff hn, zero_add]

/-- With zero right input, each positive degree gives the corresponding divided power of `x`. -/
@[simp]
theorem expProductSubOneCoeff_zero_right (x : R) {n : ℕ} (hn : n ≠ 0) :
    expProductSubOneCoeff x 0 n = dividedPower n x := by
  rw [(Commute.zero_right x).expProductSubOneCoeff hn, add_zero]

/-- With both inputs zero, every coefficient vanishes. -/
@[simp]
theorem expProductSubOneCoeff_zero_zero (n : ℕ) : expProductSubOneCoeff (0 : R) 0 n = 0 := by
  by_cases hn : n = 0 <;> simp [hn]

open PowerSeries

/-- The coefficient of `t ^ n` in `(exp(t x) * exp(t y) - 1) ^ (j + 1)`. -/
def expProductSubOneSuccPowCoeff (x y : R) (j n : ℕ) : R :=
  coeff n (PowerSeries.mk (expProductSubOneCoeff x y) ^ (j + 1))

/-- The formal power defining the coefficients in the logarithm expansion. -/
theorem expProductSubOneSuccPowCoeff_def (x y : R) (j n : ℕ) :
    expProductSubOneSuccPowCoeff x y j n =
      coeff n (PowerSeries.mk (expProductSubOneCoeff x y) ^ (j + 1)) := (rfl)

/-- Index zero gives the coefficients of the product minus one. -/
@[simp]
theorem expProductSubOneSuccPowCoeff_zero (x y : R) (n : ℕ) :
    expProductSubOneSuccPowCoeff x y 0 n = expProductSubOneCoeff x y n := by
  simp [expProductSubOneSuccPowCoeff_def]

/-- Each successive power is a convolution with the product minus one on the right.
Its zero constant coefficient removes the term with `k = n`. -/
theorem expProductSubOneSuccPowCoeff_succ (x y : R) (j n : ℕ) :
    expProductSubOneSuccPowCoeff x y (j + 1) n =
      ∑ k ∈ range n, expProductSubOneSuccPowCoeff x y j k * expProductSubOneCoeff x y (n - k) := by
  rw [expProductSubOneSuccPowCoeff_def, pow_succ, coeff_mul_of_constantCoeff_eq_zero_right]
  · simp only [coeff_mk, expProductSubOneSuccPowCoeff_def]
  · simp

/-- At the origin every coefficient of every positive power vanishes. -/
@[simp]
theorem expProductSubOneSuccPowCoeff_zero_zero (j n : ℕ) :
    expProductSubOneSuccPowCoeff (0 : R) 0 j n = 0 := by
  cases j <;> simp [expProductSubOneSuccPowCoeff_succ]

/-- A positive power has no terms below its exponent. -/
@[simp]
theorem expProductSubOneSuccPowCoeff_eq_zero_of_le (x y : R) {j n : ℕ} (h : n ≤ j) :
    expProductSubOneSuccPowCoeff x y j n = 0 := by
  rw [expProductSubOneSuccPowCoeff_def]
  exact coeff_pow_eq_zero_of_lt (by simp) (Nat.lt_succ_of_le h)

end TauCeti.BCH
