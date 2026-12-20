/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# Splitting a multivariate power series along the exponent of one variable

For a variable `Xᵢ`, this file defines two `R`-linear operations on `MvPowerSeries σ R`:

* the **truncation below degree `k` in `Xᵢ`**, `MvPowerSeries.varTrunc i k`, which keeps the
  monomials of a series in which `Xᵢ` has exponent less than `k`;
* the **coefficient of `Xᵢᵐ`**, `MvPowerSeries.varCoeff i m`, the series `fₘ` not involving `Xᵢ`
  with `f = ∑ₘ fₘ Xᵢᵐ` coefficientwise.

Unlike an identification of `MvPowerSeries σ R` with power series in `Xᵢ` over series in the
other variables, both operations stay inside `MvPowerSeries σ R`, so they restrict to subrings
cut out by coefficient conditions, such as rings of restricted series.

## Main definitions

* `MvPowerSeries.varTrunc`: the truncation below degree `k` in `Xᵢ`.
* `MvPowerSeries.varCoeff`: the coefficient of `Xᵢᵐ`, a series not involving `Xᵢ`.

## Main results

* `MvPowerSeries.coeff_varTrunc`, `MvPowerSeries.coeff_varCoeff`: the coefficient formulas.
-/

public section

namespace MvPowerSeries

open Finsupp

variable {σ R : Type*} [Semiring R]

/-- The **truncation below degree `k` in `Xᵢ`**: the `R`-linear map keeping the monomials of a
series in which `Xᵢ` has exponent less than `k`. -/
def varTrunc (i : σ) (k : ℕ) : MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R where
  toFun f t := if t i < k then coeff t f else 0
  map_add' f g := funext fun t ↦ by
    change (if t i < k then coeff t (f + g) else 0) =
      (if t i < k then coeff t f else 0) + (if t i < k then coeff t g else 0)
    split_ifs <;> simp
  map_smul' a f := funext fun t ↦ by
    change (if t i < k then coeff t (a • f) else 0) =
      a • (if t i < k then coeff t f else 0)
    split_ifs <;> simp

/-- The coefficients of the truncation below degree `k` in `Xᵢ`. -/
@[simp]
theorem coeff_varTrunc (i : σ) (k : ℕ) (f : MvPowerSeries σ R) (t : σ →₀ ℕ) :
    coeff t (varTrunc i k f) = if t i < k then coeff t f else 0 :=
  coeff_apply _ t

/-- The **coefficient of `Xᵢᵐ`**: the `R`-linear map sending `f` to the series `fₘ` not involving
`Xᵢ` with `[Xᵗ] fₘ = [X^(t + m eᵢ)] f` when `tᵢ = 0`, so that `f = ∑ₘ fₘ Xᵢᵐ` coefficientwise. -/
noncomputable def varCoeff (i : σ) (m : ℕ) : MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R where
  toFun f t := if t i = 0 then coeff (t + single i m) f else 0
  map_add' f g := funext fun t ↦ by
    change (if t i = 0 then coeff (t + single i m) (f + g) else 0) =
      (if t i = 0 then coeff (t + single i m) f else 0) +
        (if t i = 0 then coeff (t + single i m) g else 0)
    split_ifs <;> simp
  map_smul' a f := funext fun t ↦ by
    change (if t i = 0 then coeff (t + single i m) (a • f) else 0) =
      a • (if t i = 0 then coeff (t + single i m) f else 0)
    split_ifs <;> simp

/-- The coefficients of the coefficient of `Xᵢᵐ`. -/
@[simp]
theorem coeff_varCoeff (i : σ) (m : ℕ) (f : MvPowerSeries σ R) (t : σ →₀ ℕ) :
    coeff t (varCoeff i m f) = if t i = 0 then coeff (t + single i m) f else 0 :=
  coeff_apply _ t

end MvPowerSeries
