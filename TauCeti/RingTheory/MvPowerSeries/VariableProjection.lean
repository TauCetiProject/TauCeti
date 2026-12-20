/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# Splitting a multivariate power series along the exponent of one variable

This file defines three `R`-linear operations on `MvPowerSeries σ R`:

* the **restriction of the support to a set `S` of exponents**, `MvPowerSeries.restrictSupport S`,
  which keeps the monomials of a series whose exponents lie in `S`;
* the **truncation below degree `k` in `Xᵢ`**, `MvPowerSeries.varTrunc i k`, the restriction of
  the support to the exponents in which `Xᵢ` has exponent less than `k`;
* the **coefficient of `Xᵢᵐ`**, `MvPowerSeries.varCoeff i m`, the series `fₘ` not involving `Xᵢ`
  with `f = ∑ₘ fₘ Xᵢᵐ` coefficientwise.

Unlike an identification of `MvPowerSeries σ R` with power series in `Xᵢ` over series in the
other variables, these operations stay inside `MvPowerSeries σ R`, so they restrict to subrings
cut out by coefficient conditions, such as rings of restricted series.

## Main definitions

* `MvPowerSeries.restrictSupport`: the restriction of the support to a set of exponents.
* `MvPowerSeries.varTrunc`: the truncation below degree `k` in `Xᵢ`.
* `MvPowerSeries.varCoeff`: the coefficient of `Xᵢᵐ`, a series not involving `Xᵢ`.

## Main results

* `MvPowerSeries.coeff_restrictSupport`, `MvPowerSeries.coeff_varTrunc`,
  `MvPowerSeries.coeff_varCoeff`: the coefficient formulas.
* `MvPowerSeries.restrictSupport_restrictSupport`: restricting the support to `T` and then to `S`
  restricts it to `S ∩ T`.
* `MvPowerSeries.restrictSupport_eq_zero_iff`: the kernel of the restriction to `S` consists of
  the series with no monomial whose exponent lies in `S`.
* `MvPowerSeries.varTrunc_eq_sum`: the truncation is `∑_{m < k} fₘ Xᵢᵐ`.
-/

public section

namespace MvPowerSeries

open Finsupp

variable {σ R : Type*} [Semiring R]

section RestrictSupport

/-- The **restriction of the support to `S`**: the `R`-linear map keeping the monomials of a
series whose exponents lie in `S`. -/
noncomputable def restrictSupport (S : Set (σ →₀ ℕ)) :
    MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R where
  toFun f := S.indicator fun t ↦ coeff t f
  map_add' f g := funext fun t ↦ by
    classical
    change S.indicator (fun t ↦ coeff t (f + g)) t =
      S.indicator (fun t ↦ coeff t f) t + S.indicator (fun t ↦ coeff t g) t
    simp only [Set.indicator_apply]
    split_ifs <;> simp
  map_smul' a f := funext fun t ↦ by
    classical
    change S.indicator (fun t ↦ coeff t (a • f)) t = a • S.indicator (fun t ↦ coeff t f) t
    simp only [Set.indicator_apply]
    split_ifs <;> simp

/-- The coefficients of the restriction of the support to `S`. -/
@[simp]
theorem coeff_restrictSupport (S : Set (σ →₀ ℕ)) (f : MvPowerSeries σ R) (t : σ →₀ ℕ)
    [Decidable (t ∈ S)] :
    coeff t (restrictSupport S f) = if t ∈ S then coeff t f else 0 :=
  (coeff_apply _ t).trans (Set.indicator_apply S _ t)

/-- Restricting the support to `T` and then to `S` restricts it to `S ∩ T`. -/
@[simp]
theorem restrictSupport_restrictSupport (S T : Set (σ →₀ ℕ)) (f : MvPowerSeries σ R) :
    restrictSupport S (restrictSupport T f) = restrictSupport (S ∩ T) f := by
  classical
  ext t
  simp only [coeff_restrictSupport, Set.mem_inter_iff]
  split_ifs <;> simp_all

/-- The kernel of the restriction of the support to `S`: it vanishes exactly on the series with no
monomial whose exponent lies in `S`. -/
theorem restrictSupport_eq_zero_iff {S : Set (σ →₀ ℕ)} {f : MvPowerSeries σ R} :
    restrictSupport S f = 0 ↔ ∀ t ∈ S, coeff t f = 0 := by
  classical
  rw [MvPowerSeries.ext_iff]
  refine forall_congr' fun t ↦ ?_
  rw [coeff_restrictSupport, map_zero]
  split_ifs with h <;> simp [h]

end RestrictSupport

section VarTrunc

/-- The **truncation below degree `k` in `Xᵢ`**: the `R`-linear map keeping the monomials of a
series in which `Xᵢ` has exponent less than `k`. -/
noncomputable def varTrunc (i : σ) (k : ℕ) : MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R :=
  restrictSupport {t | t i < k}

/-- The truncation below degree `k` in `Xᵢ` is the restriction of the support to the exponents
in which `Xᵢ` has exponent less than `k`. -/
theorem varTrunc_eq_restrictSupport (i : σ) (k : ℕ) :
    (varTrunc i k : MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R) = restrictSupport {t | t i < k} :=
  (rfl)

/-- The coefficients of the truncation below degree `k` in `Xᵢ`. -/
@[simp]
theorem coeff_varTrunc (i : σ) (k : ℕ) (f : MvPowerSeries σ R) (t : σ →₀ ℕ) :
    coeff t (varTrunc i k f) = if t i < k then coeff t f else 0 := by
  rw [varTrunc_eq_restrictSupport]
  exact coeff_restrictSupport {t | t i < k} f t

/-- Truncating twice in the same variable is truncating once, at the smaller degree. -/
@[simp]
theorem varTrunc_varTrunc (i : σ) (k l : ℕ) (f : MvPowerSeries σ R) :
    varTrunc i k (varTrunc i l f) = varTrunc i (min k l) f := by
  simp only [varTrunc_eq_restrictSupport, restrictSupport_restrictSupport]
  congr 2
  ext t
  simp

/-- The kernel of the truncation below degree `k` in `Xᵢ`: it vanishes exactly on the series with
no monomial in which `Xᵢ` has exponent less than `k`. -/
theorem varTrunc_eq_zero_iff {i : σ} {k : ℕ} {f : MvPowerSeries σ R} :
    varTrunc i k f = 0 ↔ ∀ t : σ →₀ ℕ, t i < k → coeff t f = 0 := by
  rw [varTrunc_eq_restrictSupport, restrictSupport_eq_zero_iff]
  rfl

end VarTrunc

section VarCoeff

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

/-- The monomials of `fₘ Xᵢᵐ` are the monomials of `f` in which `Xᵢ` has exponent `m`. -/
theorem coeff_varCoeff_mul_X_pow (i : σ) (m : ℕ) (f : MvPowerSeries σ R) (t : σ →₀ ℕ) :
    coeff t (varCoeff i m f * X i ^ m) = if t i = m then coeff t f else 0 := by
  rw [X_pow_eq, coeff_mul_monomial, mul_one]
  split_ifs with h h' h'
  · simp [h', tsub_add_cancel_of_le h]
  · have := single_le_iff.mp h
    rw [coeff_varCoeff]
    exact ite_eq_right_iff.mpr fun h'' ↦ absurd h'' (by rw [tsub_apply, single_eq_same]; omega)
  · exact absurd (single_le_iff.mpr h'.ge) h
  · rfl

/-- **The truncation is a polynomial in `Xᵢ`**: `f_{<k} = ∑_{m < k} fₘ Xᵢᵐ`. -/
theorem varTrunc_eq_sum (i : σ) (k : ℕ) (f : MvPowerSeries σ R) :
    varTrunc i k f = ∑ m ∈ Finset.range k, varCoeff i m f * X i ^ m :=
  MvPowerSeries.ext fun t ↦ by
    rw [coeff_varTrunc, map_sum]
    simp_rw [coeff_varCoeff_mul_X_pow]
    simp only [Finset.sum_ite_eq, Finset.mem_range]

end VarCoeff

end MvPowerSeries
