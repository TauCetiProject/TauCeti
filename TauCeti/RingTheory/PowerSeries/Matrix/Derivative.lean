/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.Derivation.Matrix.Basic
public import TauCeti.RingTheory.PowerSeries.Matrix.Basic
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# The entrywise derivative of a matrix of power series

For a matrix `M` of power series, `M.map d⁄dX` is the matrix of the formal derivatives of its
entries. This file computes its coefficient matrices, names it `Matrix.formalDeriv` and proves the
rules of calculus for it.

## Main definitions

* `Matrix.formalDeriv`: the entrywise formal derivative.

## Main results

* `PowerSeries.map_coeff_map_derivative`: the coefficients of the entrywise derivative.
* `PowerSeries.map_coeff_X_pow_smul_map_derivative`: the coefficients of `X^(r+1)` times the
  entrywise derivative.
* `PowerSeries.map_coeff_X_pow_smul_formalDeriv`: multiplication by `X^(r+1)` after differentiation
  raises the order when `r ≥ 1`.
* `Matrix.formalDeriv_mul`: the product rule.
-/

public section

namespace PowerSeries

open Matrix

variable {R : Type*} {m n : Type*}

section CommSemiring

variable [CommSemiring R]

/-- The `k`-th coefficient matrix of the entrywise derivative of `M` is `(k + 1) Mₖ₊₁`. -/
theorem map_coeff_map_derivative (M : Matrix m n R⟦X⟧) (k : ℕ) :
    (M.map d⁄dX).map (coeff k) = (k + 1) • M.map (coeff (k + 1)) := by
  ext i j
  simp [coeff_derivative, nsmul_eq_mul, mul_comm]

/-- The `k`-th coefficient matrix of `X^(r+1) M′`, for the entrywise derivative `M′`, is
`(k - r) Mₖ₋ᵣ` for `k > r` and `0` otherwise. -/
theorem map_coeff_X_pow_smul_map_derivative (M : Matrix m n R⟦X⟧) (r k : ℕ) :
    ((X ^ (r + 1) : R⟦X⟧) • M.map d⁄dX).map (coeff k) =
      if r < k then (k - r) • M.map (coeff (k - r)) else 0 := by
  -- Write `X^(r+1) M′ = X^r (X M′)` and use the coefficients of `X M′`.
  ext i j
  rw [map_apply, Matrix.smul_apply, map_apply, smul_eq_mul, pow_succ, mul_assoc, coeff_X_pow_mul',
    coeff_X_mul_derivative]
  split_ifs with h₁ h₂ h₂
  · simp [nsmul_eq_mul]
  · simp [le_antisymm h₁ (not_lt.1 h₂)]
  · exact absurd h₂.le h₁
  · simp

end CommSemiring

end PowerSeries

open PowerSeries

namespace Matrix

section CommSemiring

variable {l m n R : Type*} [CommSemiring R]

/-- The entrywise formal derivative of a matrix of power series. -/
noncomputable def formalDeriv (T : Matrix m n R⟦X⟧) : Matrix m n R⟦X⟧ :=
  T.map d⁄dX

/-- The derivative is taken entry by entry. -/
theorem formalDeriv_def (T : Matrix m n R⟦X⟧) :
    T.formalDeriv = T.map d⁄dX :=
  (rfl)

/-- The entries of the derivative are the derivatives of the entries. -/
@[simp]
theorem formalDeriv_apply (T : Matrix m n R⟦X⟧) (i : m) (j : n) :
    T.formalDeriv i j = d⁄dX (T i j) :=
  (rfl)

/-- The derivative of the zero matrix vanishes. -/
@[simp]
theorem formalDeriv_zero : (0 : Matrix m n R⟦X⟧).formalDeriv = 0 := by
  ext
  simp

/-- The derivative is additive. -/
@[simp]
theorem formalDeriv_add (T U : Matrix m n R⟦X⟧) :
    (T + U).formalDeriv = T.formalDeriv + U.formalDeriv := by
  ext
  simp

/-- The derivative of the identity matrix vanishes. -/
@[simp]
theorem formalDeriv_one [DecidableEq n] : (1 : Matrix n n R⟦X⟧).formalDeriv = 0 :=
  Derivation.map_matrix_one d⁄dX

/-- The derivative of a matrix of constants vanishes. -/
@[simp]
theorem formalDeriv_map_C (M : Matrix m n R) : (M.map C).formalDeriv = 0 := by
  ext
  simp

/-- The Leibniz rule for a scalar multiple. -/
@[simp]
theorem formalDeriv_smul (f : R⟦X⟧) (T : Matrix m n R⟦X⟧) :
    (f • T).formalDeriv = d⁄dX f • T + f • T.formalDeriv := by
  ext i j : 1
  simp only [formalDeriv_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    Derivation.leibniz]
  ring

/-- The Leibniz rule for the entrywise derivative of a matrix product. -/
@[simp]
theorem formalDeriv_mul [Fintype m] (T : Matrix l m R⟦X⟧) (U : Matrix m n R⟦X⟧) :
    (T * U).formalDeriv = T.formalDeriv * U + T * U.formalDeriv :=
  Derivation.map_matrix_mul d⁄dX T U

end CommSemiring

/-- The derivative commutes with subtraction. -/
@[simp]
theorem formalDeriv_sub {m n R : Type*} [CommRing R] (T U : Matrix m n R⟦X⟧) :
    (T - U).formalDeriv = T.formalDeriv - U.formalDeriv := by
  ext
  simp

/-- The derivative commutes with negation. -/
@[simp]
theorem formalDeriv_neg {m n R : Type*} [CommRing R] (T : Matrix m n R⟦X⟧) :
    (-T).formalDeriv = -T.formalDeriv := by
  ext
  simp

end Matrix

/-- Multiplication by `X^(r+1)` after differentiation raises the order when `r ≥ 1`. -/
theorem PowerSeries.map_coeff_X_pow_smul_formalDeriv {m n R : Type*} [CommSemiring R]
    {r k : ℕ} (hr : 1 ≤ r) {D : Matrix m n R⟦X⟧} (hD : ∀ j < k, D.map (coeff j) = 0) :
    ((X ^ (r + 1) : R⟦X⟧) • D.formalDeriv).map (coeff k) = 0 := by
  rw [Matrix.formalDeriv_def, map_coeff_X_pow_smul_map_derivative]
  split
  · rw [hD _ (by omega), smul_zero]
  · rfl
