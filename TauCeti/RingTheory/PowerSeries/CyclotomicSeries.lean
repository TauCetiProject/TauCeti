/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.MahlerDerivation
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.RingTheory.PowerSeries.Binomial

/-!
# The cyclotomic series `f_a`, the smoothing series `F_a` and their logarithmic derivatives

For a natural number `a`, the *cyclotomic series* is the finite geometric sum

`f_a(T) = ∑_{0 ≤ i < a} (1 + T) ^ i`,

so that `T f_a = (1 + T) ^ a - 1` (`PowerSeries.X_mul_cyclotomicSeries`). It is the polynomial
`((1 + T) ^ a - 1) / T` with the division by `T` carried out exactly: its coefficients are
`f_a[n] = choose a (n + 1)` (`PowerSeries.coeff_cyclotomicSeries`), so `f_0 = 0`, `f_1 = 1` and
`f_3 = 3 + 3T + T²`. Its constant coefficient is `a`, and `f_a` is a unit of `R⟦T⟧` exactly when
`a` is a unit of `R` (`PowerSeries.isUnit_cyclotomicSeries_iff`). Over `ℤ_p` with `p ∤ a` this is
the series `((1 + T) ^ a - 1) / T` of a `p`-adic cyclotomic unit, `(ζ ^ a - 1) / (ζ - 1)` at
`T = ζ - 1`. Along products of parameters, `f_(a b) = f_a · f_b((1 + T) ^ a - 1)`
(`PowerSeries.cyclotomicSeries_mul`). When `a` is a unit of `R`, `f_a` is the value of the
*cyclotomic unit series* `u_a = cyclotomicSeriesUnit a ha`, a unit of `R⟦T⟧`.

When `a` is a unit of `R`, the *smoothing series* `F_a = smoothingSeries a ha` is the unique
power series with

`T f_a F_a = f_a - a`  (`PowerSeries.smoothingSeries_spec`, `PowerSeries.eq_smoothingSeries_iff`).

Formally `F_a = 1 / T - a / ((1 + T) ^ a - 1)`; neither term on the right is a power series, but
their difference is. Over `ℤ_p` with `p ∤ a`, this is the series that the theory of `p`-adic
measures identifies with the Amice transform of the Bernoulli distribution smoothed by `a`
(Rodrigues Jacinto–Williams, Proposition 4.11), whose moments are
`(1 - a ^ (k + 1)) B_(k+1) / (k + 1)`; that comparison is not made in this file. Here everything
is algebraic and holds over an arbitrary commutative ring: the inverse of `f_a` is the unit
inverse in `R⟦T⟧`, and no division by `T` or by `2` is used. The constant coefficient
satisfies `2 F_a[0] = a - 1` (`PowerSeries.two_mul_constantCoeff_smoothingSeries`), so it is
`(a - 1) / 2` when `2` is a unit (`PowerSeries.constantCoeff_smoothingSeries_of_isUnit_two`); for
`a = 3` over `ℤ₂`, where `2` is not a unit, it still gives `F_3[0] = 1`. The coefficients of `F_a`
satisfy `a F_a[n] = choose a (n + 2) - ∑_{i < n} choose a (n - i + 1) F_a[i]`
(`PowerSeries.natCast_mul_coeff_smoothingSeries`), the coefficientwise form of
`f_a F_a = (f_a - a) / T`. Both series commute with every change of coefficients
(`PowerSeries.map_cyclotomicSeries`, `PowerSeries.map_smoothingSeries`).

The two series are tied together by the weighted logarithmic derivative
`Δ(u) = (1 + T) u' u⁻¹` of `PowerSeries.mahlerLogDeriv`: clearing denominators,
`T f_a Δ(u_a) = a (1 + T) ^ a - (1 + T) f_a`, and therefore

`Δ(u_a) = (a - 1) - F_a`  (`PowerSeries.mahlerLogDeriv_cyclotomicSeriesUnit`).

This is the identity through which the Coleman map sends the norm-compatible cyclotomic units to
the smoothed Bernoulli measure. For the parameter `-a`, the series `-(1 + T) ^ (-a) f_a`, with
`(1 + T) ^ (-a)` the binomial series, plays the role of `((1 + T) ^ (-a) - 1) / T`; it is a unit
exactly when `a` is, and a unit `v` with this value has `Δ(v) = -1 - F_a`
(`PowerSeries.mahlerLogDeriv_eq_neg_one_sub_smoothingSeries`), which is the formula for `Δ(u_a)`
read at `-a` with `F_a - a` as the smoothing series of `-a`.

## Main definitions

* `PowerSeries.cyclotomicSeries a`: the series `f_a = ∑_{i < a} (1 + T) ^ i`.
* `PowerSeries.cyclotomicSeriesUnit a ha`: the series `f_a` as a unit, for `a` a unit.
* `PowerSeries.smoothingSeries a ha`: the series `F_a` with `T f_a F_a = f_a - a`, for `a` a unit.

## Main results

* `PowerSeries.cyclotomicSeries_mul`: `f_(a b) = f_a · f_b((1 + T) ^ a - 1)`.
* `PowerSeries.X_mul_cyclotomicSeries_mul_mahlerLogDeriv_cyclotomicSeriesUnit`:
  `T f_a Δ(u_a) = a (1 + T) ^ a - (1 + T) f_a`.
* `PowerSeries.mahlerLogDeriv_cyclotomicSeriesUnit`: `Δ(u_a) = (a - 1) - F_a`.
* `PowerSeries.mahlerLogDeriv_eq_neg_add_mahlerLogDeriv_cyclotomicSeriesUnit`,
  `PowerSeries.mahlerLogDeriv_eq_neg_one_sub_smoothingSeries`: for a unit `v` with value
  `-(1 + T) ^ (-a) f_a`, `Δ(v) = -a + Δ(u_a) = -1 - F_a`.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, Essential Number
  Theory 4 (2025), §4 (Proposition 4.4, Definition 4.10 and Proposition 4.11) and §10.2
  (Proposition 10.4 and Lemma 10.5) and §12.2 (Definition 12.8, Proposition 12.5).
-/

public section

noncomputable section

open Finset

namespace PowerSeries

variable {R S : Type*}

section Semiring

variable [Semiring R]

/-- The cyclotomic series `f_a = ∑_{i < a} (1 + X) ^ i`, so that `X f_a = (1 + X) ^ a - 1`. -/
def cyclotomicSeries (a : ℕ) : R⟦X⟧ :=
  ∑ i ∈ range a, (1 + X) ^ i

theorem cyclotomicSeries_def (a : ℕ) :
    (cyclotomicSeries a : R⟦X⟧) = ∑ i ∈ range a, (1 + X) ^ i := (rfl)

@[simp]
theorem cyclotomicSeries_zero : (cyclotomicSeries 0 : R⟦X⟧) = 0 := by
  simp [cyclotomicSeries_def]

@[simp]
theorem cyclotomicSeries_one : (cyclotomicSeries 1 : R⟦X⟧) = 1 := by
  simp [cyclotomicSeries_def]

theorem cyclotomicSeries_succ (a : ℕ) :
    (cyclotomicSeries (a + 1) : R⟦X⟧) = cyclotomicSeries a + (1 + X) ^ a := by
  simp [cyclotomicSeries_def, sum_range_succ]

/-- The coefficients of `(1 + X) ^ a` are the binomial coefficients. -/
theorem coeff_one_add_X_pow (a n : ℕ) : coeff n ((1 + X : R⟦X⟧) ^ a) = (a.choose n : R) := by
  rw [show (1 + X : R⟦X⟧) ^ a = ((1 + Polynomial.X : Polynomial R) ^ a : Polynomial R) by simp,
    Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

/-- The coefficients of the cyclotomic series: `f_a[n] = choose a (n + 1)`. -/
@[simp]
theorem coeff_cyclotomicSeries (a n : ℕ) :
    coeff n (cyclotomicSeries a : R⟦X⟧) = (a.choose (n + 1) : R) := by
  induction a with
  | zero => simp
  | succ a ih =>
    simp [cyclotomicSeries_succ, ih, coeff_one_add_X_pow, Nat.choose_succ_succ', add_comm]

@[simp]
theorem constantCoeff_cyclotomicSeries (a : ℕ) :
    constantCoeff (cyclotomicSeries a : R⟦X⟧) = a := by
  simp [← coeff_zero_eq_constantCoeff_apply]

/-- The cyclotomic series commutes with every change of coefficients. -/
@[simp]
theorem map_cyclotomicSeries [Semiring S] (f : R →+* S) (a : ℕ) :
    map f (cyclotomicSeries a : R⟦X⟧) = cyclotomicSeries a := by
  simp [cyclotomicSeries_def]

end Semiring

section Ring

variable [Ring R]

/-- The denominator factorization `X f_a = (1 + X) ^ a - 1`. -/
theorem X_mul_cyclotomicSeries (a : ℕ) :
    X * (cyclotomicSeries a : R⟦X⟧) = (1 + X) ^ a - 1 := by
  rw [cyclotomicSeries_def, ← mul_geom_sum, add_sub_cancel_left]

/-- The cyclotomic series `f_a` is a unit of `R⟦X⟧` exactly when `a` is a unit of `R`. -/
theorem isUnit_cyclotomicSeries_iff {a : ℕ} :
    IsUnit (cyclotomicSeries a : R⟦X⟧) ↔ IsUnit (a : R) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_cyclotomicSeries]

end Ring

section CommRing

variable [CommRing R] [CommRing S]

/-- The cyclotomic series multiplies along products of parameters:
`f_(a b) = f_a · f_b((1 + X) ^ a - 1)`. -/
theorem cyclotomicSeries_mul (a b : ℕ) :
    (cyclotomicSeries (a * b) : R⟦X⟧) =
      cyclotomicSeries a * (cyclotomicSeries b : R⟦X⟧).subst ((1 + X : R⟦X⟧) ^ a - 1) := by
  have hg : HasSubst ((1 + X : R⟦X⟧) ^ a - 1) := .of_constantCoeff_zero' (by simp)
  have h := congrArg (substAlgHom hg) (X_mul_cyclotomicSeries (R := R) b)
  simp only [map_mul, map_sub, map_pow, map_add, map_one, substAlgHom_X] at h
  rw [coe_substAlgHom] at h
  refine X_mul_cancel ?_
  rw [← mul_assoc, X_mul_cyclotomicSeries, X_mul_cyclotomicSeries, h]
  ring

/-- The **cyclotomic unit series** `u_a`: for `a` a unit of `R`, the cyclotomic series `f_a` as a
unit of `R⟦X⟧` (`PowerSeries.coe_cyclotomicSeriesUnit`). Its inverse is the formal inverse of
`f_a`. Over `ℤ_p` with `p ∤ a` it is the Coleman power series of the norm-compatible cyclotomic
units `(ζ ^ a - 1) / (ζ - 1)`. -/
def cyclotomicSeriesUnit (a : ℕ) (ha : IsUnit (a : R)) : R⟦X⟧ˣ :=
  (isUnit_cyclotomicSeries_iff.2 ha).unit

@[simp]
theorem coe_cyclotomicSeriesUnit (a : ℕ) (ha : IsUnit (a : R)) :
    (cyclotomicSeriesUnit a ha : R⟦X⟧) = cyclotomicSeries a := IsUnit.unit_spec _

/-- A unit of `R⟦X⟧` is the cyclotomic unit series exactly when its value is `f_a`. -/
theorem eq_cyclotomicSeriesUnit_iff {a : ℕ} (ha : IsUnit (a : R)) {u : R⟦X⟧ˣ} :
    u = cyclotomicSeriesUnit a ha ↔ (u : R⟦X⟧) = cyclotomicSeries a := by
  rw [Units.ext_iff, coe_cyclotomicSeriesUnit]

@[simp]
theorem cyclotomicSeriesUnit_one (ha : IsUnit ((1 : ℕ) : R)) : cyclotomicSeriesUnit 1 ha = 1 := by
  rw [eq_comm, eq_cyclotomicSeriesUnit_iff, Units.val_one, cyclotomicSeries_one]

/-- `f_a` times the inverse of the unit `u_a` is `1`. -/
@[simp]
theorem cyclotomicSeries_mul_inv_cyclotomicSeriesUnit (a : ℕ) (ha : IsUnit (a : R)) :
    (cyclotomicSeries a : R⟦X⟧) * ↑(cyclotomicSeriesUnit a ha)⁻¹ = 1 := by
  rw [← coe_cyclotomicSeriesUnit a ha, Units.mul_inv]

/-- The constant coefficient of `u_a⁻¹` is the inverse of `a`. -/
@[simp]
theorem constantCoeff_inv_cyclotomicSeriesUnit (a : ℕ) (ha : IsUnit (a : R)) :
    constantCoeff (((cyclotomicSeriesUnit a ha)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = ↑ha.unit⁻¹ := by
  refine Units.eq_inv_of_mul_eq_one_left ?_
  simpa only [map_mul, map_one, constantCoeff_cyclotomicSeries, IsUnit.unit_spec, mul_comm] using
    congrArg constantCoeff (cyclotomicSeries_mul_inv_cyclotomicSeriesUnit a ha)

/-- The cyclotomic unit series commutes with every change of coefficients. -/
@[simp]
theorem map_cyclotomicSeriesUnit (f : R →+* S) {a : ℕ} (ha : IsUnit (a : R)) :
    Units.map (map f : R⟦X⟧ →* S⟦X⟧) (cyclotomicSeriesUnit a ha) =
      cyclotomicSeriesUnit a (by simpa using ha.map f) := by
  simp [eq_cyclotomicSeriesUnit_iff]

/-- The smoothing series: for `a` a unit, the power series `F_a` with `X f_a F_a = f_a - a`
(`smoothingSeries_spec`), formally `1 / X - a / ((1 + X) ^ a - 1)`. It is the quotient
`∑ₙ f_a[n + 1] Xⁿ` of `f_a - a` by `X`, multiplied by the unit inverse of `f_a`. -/
def smoothingSeries (a : ℕ) (ha : IsUnit (a : R)) : R⟦X⟧ :=
  mk (fun n ↦ coeff (n + 1) (cyclotomicSeries a : R⟦X⟧)) * ↑(cyclotomicSeriesUnit a ha)⁻¹

/-- The defining equation `X f_a F_a = f_a - a` of the smoothing series. -/
theorem smoothingSeries_spec (a : ℕ) (ha : IsUnit (a : R)) :
    X * cyclotomicSeries a * smoothingSeries a ha = cyclotomicSeries a - C (a : R) := by
  have hQ := sub_const_eq_X_mul_shift (cyclotomicSeries a : R⟦X⟧)
  rw [constantCoeff_cyclotomicSeries] at hQ
  rw [smoothingSeries, hQ]
  linear_combination (X * mk fun n ↦ coeff (n + 1) (cyclotomicSeries a : R⟦X⟧)) *
    cyclotomicSeries_mul_inv_cyclotomicSeriesUnit a ha

/-- Without the factor `X`: `f_a F_a` is the quotient `∑ₙ f_a[n + 1] Xⁿ` of `f_a - a` by `X`. -/
theorem cyclotomicSeries_mul_smoothingSeries (a : ℕ) (ha : IsUnit (a : R)) :
    cyclotomicSeries a * smoothingSeries a ha = mk fun n ↦ coeff (n + 1) (cyclotomicSeries a) := by
  rw [smoothingSeries, mul_left_comm, cyclotomicSeries_mul_inv_cyclotomicSeriesUnit, mul_one]

/-- The smoothing series is the unique solution `F` of `X f_a F = f_a - a`. -/
theorem eq_smoothingSeries_iff {a : ℕ} (ha : IsUnit (a : R)) {F : R⟦X⟧} :
    F = smoothingSeries a ha ↔ X * cyclotomicSeries a * F = cyclotomicSeries a - C (a : R) := by
  refine ⟨fun h ↦ h ▸ smoothingSeries_spec a ha, fun h ↦ ?_⟩
  rw [← smoothingSeries_spec a ha, mul_assoc, mul_assoc] at h
  exact (isUnit_cyclotomicSeries_iff.2 ha).mul_left_cancel (X_mul_injective h)

/-- The coefficient recurrence of the smoothing series, the coefficientwise form of
`f_a F_a = ∑ₙ f_a[n + 1] Xⁿ`: `a F_a[n] = choose a (n + 2) - ∑_{i < n} choose a (n - i + 1) F_a[i]`.
It determines the coefficients of `F_a` one at a time, dividing only by the unit `a`. -/
theorem natCast_mul_coeff_smoothingSeries (a : ℕ) (ha : IsUnit (a : R)) (n : ℕ) :
    (a : R) * coeff n (smoothingSeries a ha) = (a.choose (n + 2) : R) -
      ∑ i ∈ range n, (a.choose (n - i + 1) : R) * coeff i (smoothingSeries a ha) := by
  have h := congrArg (coeff n) (cyclotomicSeries_mul_smoothingSeries a ha)
  rw [mul_comm, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ coeff i (smoothingSeries a ha) * coeff j (cyclotomicSeries a : R⟦X⟧)),
    sum_range_succ, coeff_mk] at h
  simp only [coeff_cyclotomicSeries, Nat.sub_self, zero_add, Nat.choose_one_right,
    mul_comm (coeff _ (smoothingSeries a ha))] at h
  linear_combination h

@[simp]
theorem smoothingSeries_one (ha : IsUnit ((1 : ℕ) : R)) : smoothingSeries 1 ha = 0 := by
  rw [eq_comm, eq_smoothingSeries_iff]
  simp

/-- The constant coefficient of the smoothing series satisfies `2 F_a[0] = a - 1`, with no
division by `2`. -/
theorem two_mul_constantCoeff_smoothingSeries (a : ℕ) (ha : IsUnit (a : R)) :
    2 * constantCoeff (smoothingSeries a ha) = a - 1 := by
  have h := congrArg (coeff 1) (smoothingSeries_spec a ha)
  simp only [mul_assoc, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, map_mul,
    constantCoeff_cyclotomicSeries, map_sub, coeff_cyclotomicSeries, coeff_C, one_ne_zero,
    ↓reduceIte, sub_zero] at h
  refine ha.mul_left_cancel ?_
  rcases a with _ | a
  · simp
  · have hc : (a + 1) * a = (a + 1).choose 2 * 2 := by
      simpa using Nat.add_one_mul_choose_eq a 1
    have hc' : (((a + 1) * a : ℕ) : R) = ((a + 1).choose 2 * 2 : ℕ) := congrArg _ hc
    push_cast at h hc' ⊢
    linear_combination 2 * h - hc'

/-- When `2` is a unit, the constant coefficient of the smoothing series is `(a - 1) / 2`. -/
theorem constantCoeff_smoothingSeries_of_isUnit_two (a : ℕ) (ha : IsUnit (a : R))
    (h2 : IsUnit (2 : R)) : constantCoeff (smoothingSeries a ha) = ↑h2.unit⁻¹ * (a - 1) := by
  rw [← two_mul_constantCoeff_smoothingSeries, ← mul_assoc, h2.val_inv_mul, one_mul]

/-- The smoothing series commutes with every change of coefficients. -/
@[simp]
theorem map_smoothingSeries (f : R →+* S) {a : ℕ} (ha : IsUnit (a : R)) :
    map f (smoothingSeries a ha) = smoothingSeries a (by simpa using ha.map f) := by
  rw [eq_smoothingSeries_iff]
  simpa using congrArg (map f) (smoothingSeries_spec a ha)

end CommRing

/-! ## Logarithmic derivatives of the cyclotomic units -/

section LogDeriv

variable [CommRing R]

/-- The cleared Mahler derivative of the cyclotomic series:
`X · ∂ f_a = a (1 + X) ^ a - (1 + X) f_a`, where `∂ = (1 + X) d/dX`. -/
theorem X_mul_mahlerDerivation_cyclotomicSeries (a : ℕ) :
    X * mahlerDerivation R (cyclotomicSeries a : R⟦X⟧) =
      (a : R⟦X⟧) * (1 + X) ^ a - (1 + X) * cyclotomicSeries a := by
  have h := congrArg (mahlerDerivation R) (X_mul_cyclotomicSeries (R := R) a)
  simp only [Derivation.leibniz, map_sub, mahlerDerivation_one_add_X_pow, mahlerDerivation_X,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul] at h
  linear_combination h

/-- The cleared logarithmic derivative of the cyclotomic unit series:
`X f_a Δ(u_a) = a (1 + X) ^ a - (1 + X) f_a`. -/
theorem X_mul_cyclotomicSeries_mul_mahlerLogDeriv_cyclotomicSeriesUnit (a : ℕ)
    (ha : IsUnit (a : R)) :
    X * cyclotomicSeries a * mahlerLogDeriv (cyclotomicSeriesUnit a ha) =
      (a : R⟦X⟧) * (1 + X) ^ a - (1 + X) * cyclotomicSeries a := by
  rw [← X_mul_mahlerDerivation_cyclotomicSeries, ← coe_cyclotomicSeriesUnit a ha,
    ← mahlerLogDeriv_mul_coe]
  ring

/-- The logarithmic derivative of the cyclotomic unit series is `Δ(u_a) = (a - 1) - F_a`, where
`F_a` is the smoothing series, the unique solution of `X f_a F_a = f_a - a`
(`PowerSeries.eq_smoothingSeries_iff`). -/
@[simp]
theorem mahlerLogDeriv_cyclotomicSeriesUnit (a : ℕ) (ha : IsUnit (a : R)) :
    mahlerLogDeriv (cyclotomicSeriesUnit a ha) = a - 1 - smoothingSeries a ha := by
  have hF := smoothingSeries_spec a ha
  rw [map_natCast] at hF
  refine X_mul_cancel ((isUnit_cyclotomicSeries_iff.2 ha).mul_left_cancel ?_)
  linear_combination X_mul_cyclotomicSeries_mul_mahlerLogDeriv_cyclotomicSeriesUnit a ha + hF -
    (a : R⟦X⟧) * X_mul_cyclotomicSeries (R := R) a

/-! ### The negative parameter

For the parameter `-a`, the role of `f_(-a) = ((1 + X) ^ (-a) - 1) / X` is played by the series
`-(1 + X) ^ (-a) f_a`, where `(1 + X) ^ (-a)` is the binomial series `binomialSeries R (-a)`.
It is not a polynomial: for `a = 1` it is `-(1 + X)⁻¹`. -/

/-- `X · (-(1 + X) ^ (-a) f_a) = (1 + X) ^ (-a) - 1`. -/
theorem X_mul_neg_binomialSeries_mul_cyclotomicSeries (a : ℕ) :
    X * (-binomialSeries R (-(a : ℤ)) * cyclotomicSeries a) = binomialSeries R (-(a : ℤ)) - 1 := by
  have h := binomialSeries_neg_mul (A := R) (a : ℤ)
  rw [binomialSeries_nat] at h
  linear_combination -binomialSeries R (-(a : ℤ)) * X_mul_cyclotomicSeries (R := R) a - h

theorem constantCoeff_neg_binomialSeries_mul_cyclotomicSeries (a : ℕ) :
    constantCoeff (-binomialSeries R (-(a : ℤ)) * cyclotomicSeries a) = -(a : R) := by
  simp

/-- `-(1 + X) ^ (-a) f_a` is a unit of `R⟦X⟧` exactly when `a` is a unit of `R`. -/
theorem isUnit_neg_binomialSeries_mul_cyclotomicSeries_iff {a : ℕ} :
    IsUnit (-binomialSeries R (-(a : ℤ)) * cyclotomicSeries a) ↔ IsUnit (a : R) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_neg_binomialSeries_mul_cyclotomicSeries,
    IsUnit.neg_iff]

/-- The logarithmic derivative of a unit `v` with value `-(1 + X) ^ (-a) f_a` is
`Δ(v) = -a + Δ(u_a)`. -/
theorem mahlerLogDeriv_eq_neg_add_mahlerLogDeriv_cyclotomicSeriesUnit {a : ℕ}
    (ha : IsUnit (a : R)) {v : R⟦X⟧ˣ}
    (hv : (v : R⟦X⟧) = -binomialSeries R (-(a : ℤ)) * cyclotomicSeries a) :
    mahlerLogDeriv v = -a + mahlerLogDeriv (cyclotomicSeriesUnit a ha) := by
  rw [mahlerLogDeriv_eq_iff, hv, ← coe_cyclotomicSeriesUnit a ha]
  simp only [neg_mul, map_neg, Derivation.leibniz, mahlerDerivation_binomialSeries, smul_eq_mul,
    Algebra.smul_def, map_natCast]
  rw [← mahlerLogDeriv_mul_coe]
  ring

/-- If `F` solves the cleared smoothing equation `X f_a F = f_a - a` for the parameter `a`, then
`F - a` solves it for the parameter `-a`, with `f_(-a) = -(1 + X) ^ (-a) f_a`. No unit hypothesis
on `a` is needed. -/
theorem X_mul_neg_binomialSeries_mul_cyclotomicSeries_mul_sub_C {a : ℕ} {F : R⟦X⟧}
    (hF : X * cyclotomicSeries a * F = cyclotomicSeries a - C (a : R)) :
    X * (-binomialSeries R (-(a : ℤ)) * cyclotomicSeries a) * (F - C (a : R)) =
      -binomialSeries R (-(a : ℤ)) * cyclotomicSeries a + C (a : R) := by
  linear_combination -binomialSeries R (-(a : ℤ)) * hF -
    C (a : R) * X_mul_neg_binomialSeries_mul_cyclotomicSeries (R := R) a

/-- The logarithmic derivative of a unit `v` with value `-(1 + X) ^ (-a) f_a` is
`Δ(v) = -1 - F_a`, where `F_a` is the smoothing series. Equivalently, with `F_a - a` as the
smoothing series of the parameter `-a`
(`PowerSeries.X_mul_neg_binomialSeries_mul_cyclotomicSeries_mul_sub_C`), this is
`Δ(v) = (-a - 1) - (F_a - a)`, the formula `Δ(u_a) = (a - 1) - F_a` read at `-a`. -/
theorem mahlerLogDeriv_eq_neg_one_sub_smoothingSeries {a : ℕ} (ha : IsUnit (a : R))
    {v : R⟦X⟧ˣ} (hv : (v : R⟦X⟧) = -binomialSeries R (-(a : ℤ)) * cyclotomicSeries a) :
    mahlerLogDeriv v = -1 - smoothingSeries a ha := by
  rw [mahlerLogDeriv_eq_neg_add_mahlerLogDeriv_cyclotomicSeriesUnit ha hv,
    mahlerLogDeriv_cyclotomicSeriesUnit]
  ring

-- Over `ℚ`, `Δ(u_3) = 2 - F_3` has linear coefficient `2 / 3`; the unweighted `f_3' / f_3` would
-- give `-1 / 3`, and the opposite sign `F_3 - 2` would give `-2 / 3`.
example : coeff 1 (mahlerLogDeriv (cyclotomicSeriesUnit 3 (by norm_num) : ℚ⟦X⟧ˣ)) = 2 / 3 := by
  have h0 := two_mul_constantCoeff_smoothingSeries (R := ℚ) 3 (by norm_num)
  have h := congrArg (coeff 2) (smoothingSeries_spec (R := ℚ) 3 (by norm_num))
  rw [mul_assoc, coeff_succ_X_mul] at h
  rw [mahlerLogDeriv_cyclotomicSeriesUnit, ← map_natCast C]
  norm_num [coeff_mul, Finset.Nat.antidiagonal_succ, coeff_zero_eq_constantCoeff_apply] at h h0 ⊢
  linarith

-- At `a = 1` the negative-parameter unit is `-(1 + X)⁻¹`, whose logarithmic derivative is `-1`.
example (v : ℚ⟦X⟧ˣ) (hv : (v : ℚ⟦X⟧) = -binomialSeries ℚ (-1 : ℤ)) : mahlerLogDeriv v = -1 := by
  rw [mahlerLogDeriv_eq_neg_one_sub_smoothingSeries (a := 1) (by simp) (by simpa using hv),
    smoothingSeries_one, sub_zero]

end LogDeriv

end PowerSeries
