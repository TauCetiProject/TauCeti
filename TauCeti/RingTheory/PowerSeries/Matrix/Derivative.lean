/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.Derivation.Matrix.Basic
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# The entrywise derivative of a matrix of power series

For a matrix `M` of power series, `M.map d⁄dX` is the matrix of the formal derivatives of its
entries. We call this matrix `Matrix.powerSeriesDerivative` and prove the
rules of calculus for it. The coefficient formulas turn both the regular equation
`Y′ = Y A - B Y` and the gauge equation `X^(r+1) T′ = A T - T B` at a singularity of
Poincaré rank `r` into recursions for coefficient matrices.

## Main definitions

* `Matrix.powerSeriesDerivative`: the entrywise formal derivative.

## Main results

* `Matrix.map_coeff_powerSeriesDerivative`: the coefficients of the entrywise derivative.
* `Matrix.map_coeff_X_pow_smul_powerSeriesDerivative`: the coefficients of `X^(r+1)` times the
  entrywise derivative.
* `Matrix.powerSeriesDerivative_mul`: the product rule.
-/

public section

open PowerSeries

namespace Matrix

section CommSemiring

variable {l m n R : Type*} [CommSemiring R]

/-- The entrywise formal derivative of a matrix of power series. -/
noncomputable def powerSeriesDerivative (T : Matrix m n R⟦X⟧) : Matrix m n R⟦X⟧ :=
  T.map d⁄dX

/-- The derivative is taken entry by entry. -/
theorem powerSeriesDerivative_def (T : Matrix m n R⟦X⟧) :
    T.powerSeriesDerivative = T.map d⁄dX :=
  (rfl)

/-- The entries of the derivative are the derivatives of the entries. -/
@[simp]
theorem powerSeriesDerivative_apply (T : Matrix m n R⟦X⟧) (i : m) (j : n) :
    T.powerSeriesDerivative i j = d⁄dX (T i j) :=
  (rfl)

/-- The `k`-th coefficient matrix of the entrywise derivative of `M` is `(k + 1) Mₖ₊₁`. -/
theorem map_coeff_powerSeriesDerivative (M : Matrix m n R⟦X⟧) (k : ℕ) :
    M.powerSeriesDerivative.map (coeff k) = (k + 1) • M.map (coeff (k + 1)) := by
  ext i j
  simp [coeff_derivative, nsmul_eq_mul, mul_comm]

/-- The `k`-th coefficient matrix of `X^(r+1) M′`, for the entrywise derivative `M′`, is
`(k - r) Mₖ₋ᵣ` for `k > r` and `0` otherwise. -/
theorem map_coeff_X_pow_smul_powerSeriesDerivative (M : Matrix m n R⟦X⟧) (r k : ℕ) :
    ((X ^ (r + 1) : R⟦X⟧) • M.powerSeriesDerivative).map (coeff k) =
      if r < k then (k - r) • M.map (coeff (k - r)) else 0 := by
  -- Write `X^(r+1) M′ = X^r (X M′)` and use the coefficients of `X M′`.
  ext i j
  rw [map_apply, Matrix.smul_apply, powerSeriesDerivative_apply, smul_eq_mul, pow_succ, mul_assoc,
    coeff_X_pow_mul', coeff_X_mul_derivative]
  split_ifs with h₁ h₂ h₂
  · simp [nsmul_eq_mul]
  · simp [le_antisymm h₁ (not_lt.1 h₂)]
  · exact absurd h₂.le h₁
  · simp

/-- The derivative of the zero matrix vanishes. -/
@[simp]
theorem powerSeriesDerivative_zero : (0 : Matrix m n R⟦X⟧).powerSeriesDerivative = 0 :=
  Matrix.map_zero d⁄dX (_root_.map_zero d⁄dX)

/-- The derivative is additive. -/
@[simp]
theorem powerSeriesDerivative_add (T U : Matrix m n R⟦X⟧) :
    (T + U).powerSeriesDerivative = T.powerSeriesDerivative + U.powerSeriesDerivative :=
  Matrix.map_add d⁄dX (_root_.map_add d⁄dX) T U

/-- The derivative of the identity matrix vanishes. -/
@[simp]
theorem powerSeriesDerivative_one [DecidableEq n] :
    (1 : Matrix n n R⟦X⟧).powerSeriesDerivative = 0 :=
  Derivation.map_matrix_one d⁄dX

/-- The derivative of a matrix of constants vanishes. -/
@[simp]
theorem powerSeriesDerivative_map_C (M : Matrix m n R) : (M.map C).powerSeriesDerivative = 0 := by
  ext
  simp

/-- The Leibniz rule for a scalar multiple. -/
@[simp]
theorem powerSeriesDerivative_smul (f : R⟦X⟧) (T : Matrix m n R⟦X⟧) :
    (f • T).powerSeriesDerivative = d⁄dX f • T + f • T.powerSeriesDerivative := by
  ext i j
  simp only [powerSeriesDerivative_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    Derivation.leibniz, add_comm, mul_comm]

/-- Entrywise differentiation commutes with change of coefficients. -/
@[simp]
theorem powerSeriesDerivative_map {S : Type*} [CommSemiring S] (f : R →+* S) (T : Matrix m n R⟦X⟧) :
    (T.map (PowerSeries.map f)).powerSeriesDerivative =
      T.powerSeriesDerivative.map (PowerSeries.map f) :=
  Matrix.ext fun i j ↦ derivative_map (T i j) f

/-- The Leibniz rule for the entrywise derivative of a matrix product. -/
@[simp]
theorem powerSeriesDerivative_mul [Fintype m] (T : Matrix l m R⟦X⟧) (U : Matrix m n R⟦X⟧) :
    (T * U).powerSeriesDerivative = T.powerSeriesDerivative * U + T * U.powerSeriesDerivative :=
  Derivation.map_matrix_mul d⁄dX T U

end CommSemiring

/-- The derivative commutes with subtraction. -/
@[simp]
theorem powerSeriesDerivative_sub {m n R : Type*} [CommRing R] (T U : Matrix m n R⟦X⟧) :
    (T - U).powerSeriesDerivative = T.powerSeriesDerivative - U.powerSeriesDerivative :=
  Matrix.map_sub d⁄dX (_root_.map_sub (derivative (R := R))) T U

/-- The derivative commutes with negation. -/
@[simp]
theorem powerSeriesDerivative_neg {m n R : Type*} [CommRing R] (T : Matrix m n R⟦X⟧) :
    (-T).powerSeriesDerivative = -T.powerSeriesDerivative :=
  Matrix.map_neg d⁄dX (_root_.map_neg (derivative (R := R))) T

end Matrix
