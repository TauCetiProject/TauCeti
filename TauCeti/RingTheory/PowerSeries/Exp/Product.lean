/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Associative

/-!
# Formal coefficients of a product of exponentials

The formal logarithm in the Baker--Campbell--Hausdorff series is expanded in powers of
`exp(t x) * exp(t y) - 1`. For elements of an associative ℚ-algebra,
`TauCeti.BCH.expProductSubOneCoeff` gives the coefficients of this difference. The constant
term vanishes and the linear coefficient is `x + y`. In each positive degree the coefficient
is a sum of products of divided powers (`TauCeti.Associative.dividedPower`), with the power
of `x` always on the left. If `x` and `y` commute, these coefficients are the divided powers
of `x + y`. In particular, if either input is zero, they are the divided powers of the other.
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

end TauCeti.BCH
