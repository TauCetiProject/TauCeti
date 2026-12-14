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

Both series extend to exponents in a binomial ring `R`, such as `ℤ_p`, with coefficients in an
`R`-algebra `A`. For `r : R`, the *binomial cyclotomic series* `q_r = binomialCyclotomicSeries A r`
is `((1 + T) ^ r - 1) / T` for the binomial series `(1 + T) ^ r = binomialSeries A r`, with
coefficients `q_r[n] = choose r (n + 1)`; when the image of `r` in `A` is a unit, the *binomial
smoothing series* `F_r = binomialSmoothingSeries r hr` is the unique power series with
`T q_r F_r = q_r - r`. At a natural exponent they are `f_a` and `F_a`
(`PowerSeries.binomialCyclotomicSeries_natCast`, `PowerSeries.binomialSmoothingSeries_natCast`),
and the coefficient recurrence and the constant coefficient of `F_a` are read off from those of
`F_r`. Along products of exponents they satisfy `q_(r s) = q_r · q_s((1 + T) ^ r - 1)` and the
cocycle `F_(r s) = F_r + r F_s((1 + T) ^ r - 1)` (`PowerSeries.binomialSmoothingSeries_mul`). At
`r = -1`, `F_(-1) = -1`. Over `ℤ_p`, `F_u` for a `p`-adic unit `u` is the Amice transform of the
smoothed Bernoulli measure of `u`.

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
* `PowerSeries.binomialCyclotomicSeries A r`: the series `q_r = ((1 + T) ^ r - 1) / T` of an
  exponent `r` in a binomial ring.
* `PowerSeries.binomialSmoothingSeries r hr`: the series `F_r` with `T q_r F_r = q_r - r`, for `r`
  with unit image.

## Main results

* `PowerSeries.cyclotomicSeries_mul`: `f_(a b) = f_a · f_b((1 + T) ^ a - 1)`.
* `PowerSeries.eq_binomialSmoothingSeries_iff`: `F_r` is the unique solution of
  `T q_r F = q_r - r`.
* `PowerSeries.algebraMap_mul_coeff_binomialSmoothingSeries`,
  `PowerSeries.two_mul_constantCoeff_binomialSmoothingSeries`: the coefficient recurrence of `F_r`
  and `2 F_r[0] = r - 1`.
* `PowerSeries.binomialCyclotomicSeries_natCast`, `PowerSeries.binomialSmoothingSeries_natCast`:
  agreement with `f_a` and `F_a` at natural exponents.
* `PowerSeries.binomialSmoothingSeries_mul`: `F_(r s) = F_r + r F_s((1 + T) ^ r - 1)`.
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

@[simp]
theorem smoothingSeries_one (ha : IsUnit ((1 : ℕ) : R)) : smoothingSeries 1 ha = 0 := by
  rw [eq_comm, eq_smoothingSeries_iff]
  simp

/-- The smoothing series commutes with every change of coefficients. -/
@[simp]
theorem map_smoothingSeries (f : R →+* S) {a : ℕ} (ha : IsUnit (a : R)) :
    map f (smoothingSeries a ha) = smoothingSeries a (by simpa using ha.map f) := by
  rw [eq_smoothingSeries_iff]
  simpa using congrArg (map f) (smoothingSeries_spec a ha)

end CommRing

/-! ## Binomial exponents

For an exponent `r` in a binomial ring `R` and a commutative `R`-algebra `A`, the binomial series
`(1 + X) ^ r = binomialSeries A r` takes the place of `(1 + X) ^ a`. The binomial cyclotomic
series `q_r = ((1 + X) ^ r - 1) / X` and the binomial smoothing series `F_r`, with
`X q_r F_r = q_r - r`, extend `f_a` and `F_a` from natural numbers to every exponent; over `ℤ_p`
they are defined for every `p`-adic unit `r`. -/

section Binomial

variable [CommRing R] [BinomialRing R] (A : Type*) {B : Type*} [CommRing A] [Algebra R A]
  [CommRing B] [Algebra R B]

/-- The binomial cyclotomic series `q_r = ((1 + X) ^ r - 1) / X` of an exponent `r` in a binomial
ring: its coefficients are `q_r[n] = choose r (n + 1)`
(`PowerSeries.coeff_binomialCyclotomicSeries`), so `X q_r = (1 + X) ^ r - 1`
(`PowerSeries.X_mul_binomialCyclotomicSeries`). At a natural exponent `a` it is the cyclotomic
series `f_a` (`PowerSeries.binomialCyclotomicSeries_natCast`). -/
def binomialCyclotomicSeries (r : R) : A⟦X⟧ :=
  mk fun n ↦ coeff (n + 1) (binomialSeries A r)

variable {A}

/-- The coefficients of the binomial cyclotomic series: `q_r[n] = choose r (n + 1)`. -/
@[simp]
theorem coeff_binomialCyclotomicSeries (r : R) (n : ℕ) :
    coeff n (binomialCyclotomicSeries A r) = algebraMap R A (Ring.choose r (n + 1)) := by
  simp [binomialCyclotomicSeries, Algebra.algebraMap_eq_smul_one]

@[simp]
theorem constantCoeff_binomialCyclotomicSeries (r : R) :
    constantCoeff (binomialCyclotomicSeries A r) = algebraMap R A r := by
  simp [← coeff_zero_eq_constantCoeff_apply]

/-- The denominator factorization `X q_r = (1 + X) ^ r - 1`. -/
theorem X_mul_binomialCyclotomicSeries (r : R) :
    X * binomialCyclotomicSeries A r = binomialSeries A r - 1 := by
  rw [binomialCyclotomicSeries, ← sub_const_eq_X_mul_shift, binomialSeries_constantCoeff, map_one]

/-- At a natural exponent, the binomial cyclotomic series is the cyclotomic series. -/
@[simp]
theorem binomialCyclotomicSeries_natCast (a : ℕ) :
    binomialCyclotomicSeries A (a : R) = cyclotomicSeries a :=
  X_mul_cancel <| by
    rw [X_mul_binomialCyclotomicSeries, binomialSeries_nat, X_mul_cyclotomicSeries]

@[simp]
theorem binomialCyclotomicSeries_one : binomialCyclotomicSeries A (1 : R) = 1 := by
  simpa using binomialCyclotomicSeries_natCast (R := R) (A := A) 1

/-- The binomial cyclotomic series commutes with every `R`-algebra map of coefficients. -/
@[simp]
theorem map_binomialCyclotomicSeries (f : A →ₐ[R] B) (r : R) :
    map (f : A →+* B) (binomialCyclotomicSeries A r) = binomialCyclotomicSeries B r := by
  ext n
  simp

/-- The binomial cyclotomic series `q_r` is a unit of `A⟦X⟧` exactly when the image of `r` in `A`
is a unit. -/
theorem isUnit_binomialCyclotomicSeries_iff {r : R} :
    IsUnit (binomialCyclotomicSeries A r) ↔ IsUnit (algebraMap R A r) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_binomialCyclotomicSeries]

/-- The binomial cyclotomic series multiplies along products of exponents:
`q_(r s) = q_r · q_s((1 + X) ^ r - 1)`. -/
theorem binomialCyclotomicSeries_mul (r s : R) :
    binomialCyclotomicSeries A (r * s) =
      binomialCyclotomicSeries A r *
        (binomialCyclotomicSeries A s).subst (binomialSeries A r - 1) := by
  have hg : HasSubst (binomialSeries A r - 1) := TauCeti.hasSubst_binomialSeries_sub_one r
  have h := congrArg (subst (binomialSeries A r - 1)) (X_mul_binomialCyclotomicSeries (A := A) s)
  rw [subst_mul hg, subst_X hg, subst_sub hg, subst_one, subst_binomialSeries_sub_one] at h
  refine X_mul_cancel ?_
  rw [X_mul_binomialCyclotomicSeries, ← mul_assoc, X_mul_binomialCyclotomicSeries, h]

/-- The binomial smoothing series: for an exponent `r` whose image in `A` is a unit, the power
series `F_r` with `X q_r F_r = q_r - r` (`PowerSeries.binomialSmoothingSeries_spec`), formally
`1 / X - r / ((1 + X) ^ r - 1)`. It is the quotient `∑ₙ q_r[n + 1] Xⁿ` of `q_r - r` by `X`,
multiplied by the unit inverse of `q_r`. At a natural exponent `a` it is the smoothing series `F_a`
(`PowerSeries.binomialSmoothingSeries_natCast`). -/
def binomialSmoothingSeries (r : R) (hr : IsUnit (algebraMap R A r)) : A⟦X⟧ :=
  mk (fun n ↦ coeff (n + 1) (binomialCyclotomicSeries A r)) *
    ↑(isUnit_binomialCyclotomicSeries_iff.2 hr).unit⁻¹

/-- Without the factor `X`: `q_r F_r` is the quotient `∑ₙ q_r[n + 1] Xⁿ` of `q_r - r` by `X`. -/
theorem binomialCyclotomicSeries_mul_binomialSmoothingSeries (r : R)
    (hr : IsUnit (algebraMap R A r)) :
    binomialCyclotomicSeries A r * binomialSmoothingSeries r hr =
      mk fun n ↦ coeff (n + 1) (binomialCyclotomicSeries A r) := by
  rw [binomialSmoothingSeries, mul_left_comm, IsUnit.mul_val_inv, mul_one]

/-- The defining equation `X q_r F_r = q_r - r` of the binomial smoothing series. -/
theorem binomialSmoothingSeries_spec (r : R) (hr : IsUnit (algebraMap R A r)) :
    X * binomialCyclotomicSeries A r * binomialSmoothingSeries r hr =
      binomialCyclotomicSeries A r - C (algebraMap R A r) := by
  have hQ := sub_const_eq_X_mul_shift (binomialCyclotomicSeries A r)
  rw [constantCoeff_binomialCyclotomicSeries] at hQ
  rw [mul_assoc, binomialCyclotomicSeries_mul_binomialSmoothingSeries, hQ]

/-- The binomial smoothing series is the unique solution `F` of `X q_r F = q_r - r`. -/
theorem eq_binomialSmoothingSeries_iff {r : R} (hr : IsUnit (algebraMap R A r)) {F : A⟦X⟧} :
    F = binomialSmoothingSeries r hr ↔ X * binomialCyclotomicSeries A r * F =
      binomialCyclotomicSeries A r - C (algebraMap R A r) := by
  refine ⟨fun h ↦ h ▸ binomialSmoothingSeries_spec r hr, fun h ↦ ?_⟩
  rw [← binomialSmoothingSeries_spec r hr, mul_assoc, mul_assoc] at h
  exact (isUnit_binomialCyclotomicSeries_iff.2 hr).mul_left_cancel (X_mul_injective h)

/-- The coefficient recurrence of the binomial smoothing series, the coefficientwise form of
`q_r F_r = ∑ₙ q_r[n + 1] Xⁿ`:
`r F_r[n] = choose r (n + 2) - ∑_{i < n} choose r (n - i + 1) F_r[i]`. It determines the
coefficients of `F_r` one at a time, dividing only by the unit `r`. -/
theorem algebraMap_mul_coeff_binomialSmoothingSeries (r : R) (hr : IsUnit (algebraMap R A r))
    (n : ℕ) :
    algebraMap R A r * coeff n (binomialSmoothingSeries r hr) =
      algebraMap R A (Ring.choose r (n + 2)) - ∑ i ∈ range n,
        algebraMap R A (Ring.choose r (n - i + 1)) * coeff i (binomialSmoothingSeries r hr) := by
  have h := congrArg (coeff n) (binomialCyclotomicSeries_mul_binomialSmoothingSeries r hr)
  rw [mul_comm, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ coeff i (binomialSmoothingSeries r hr) * coeff j (binomialCyclotomicSeries A r)),
    sum_range_succ, coeff_mk] at h
  simp only [coeff_binomialCyclotomicSeries, Nat.sub_self, zero_add, Ring.choose_one_right,
    mul_comm (coeff _ (binomialSmoothingSeries r hr))] at h
  linear_combination h

/-- The constant coefficient of the binomial smoothing series satisfies `2 F_r[0] = r - 1`, with no
division by `2`. -/
theorem two_mul_constantCoeff_binomialSmoothingSeries (r : R) (hr : IsUnit (algebraMap R A r)) :
    2 * constantCoeff (binomialSmoothingSeries r hr) = algebraMap R A r - 1 := by
  have h := algebraMap_mul_coeff_binomialSmoothingSeries r hr 0
  have hc : (2 : R) * Ring.choose r 2 = r * (r - 1) := by
    simpa [Nat.choose_one_right, Ring.choose_one_right, nsmul_eq_mul] using
      Ring.choose_smul_choose r (n := 2) (k := 1) (by norm_num)
  have hc' := congrArg (algebraMap R A) hc
  simp only [range_zero, sum_empty, sub_zero, coeff_zero_eq_constantCoeff_apply] at h
  simp only [map_mul, map_ofNat, map_sub, map_one] at hc'
  refine hr.mul_left_cancel ?_
  linear_combination 2 * h + hc'

@[simp]
theorem binomialSmoothingSeries_one (hr : IsUnit (algebraMap R A 1)) :
    binomialSmoothingSeries (1 : R) hr = 0 := by
  rw [eq_comm, eq_binomialSmoothingSeries_iff]
  simp

/-- At the exponent `-1`, where `q_(-1) = -(1 + X)⁻¹`, the binomial smoothing series is the
constant `-1`. -/
theorem binomialSmoothingSeries_neg_one (hr : IsUnit (algebraMap R A (-1))) :
    binomialSmoothingSeries (-1 : R) hr = -1 := by
  rw [eq_comm, eq_binomialSmoothingSeries_iff]
  have hq := X_mul_binomialCyclotomicSeries (A := A) (-1 : R)
  have hB : binomialSeries A (-1 : R) * (1 + X) = 1 := by
    simpa using binomialSeries_neg_mul (A := A) (1 : R)
  refine X_mul_cancel ?_
  simp only [map_neg, map_one]
  linear_combination (-X - 1) * hq - hB

/-- At a natural exponent, the binomial smoothing series is the smoothing series. -/
theorem binomialSmoothingSeries_natCast (a : ℕ) (ha : IsUnit (algebraMap R A a)) :
    binomialSmoothingSeries (a : R) ha = smoothingSeries a (by simpa using ha) := by
  rw [eq_smoothingSeries_iff, ← binomialCyclotomicSeries_natCast (R := R),
    binomialSmoothingSeries_spec, map_natCast]

/-- The binomial smoothing series commutes with every `R`-algebra map of coefficients. -/
@[simp]
theorem map_binomialSmoothingSeries (f : A →ₐ[R] B) {r : R} (hr : IsUnit (algebraMap R A r)) :
    map (f : A →+* B) (binomialSmoothingSeries r hr) =
      binomialSmoothingSeries r (by simpa using hr.map f) := by
  rw [eq_binomialSmoothingSeries_iff, ← map_binomialCyclotomicSeries f]
  simpa using congrArg (map (f : A →+* B)) (binomialSmoothingSeries_spec r hr)

/-- **The cocycle of the binomial smoothing series**:
`F_(r s) = F_r + r F_s((1 + X) ^ r - 1)`, the formal identity
`1 / X - r s / ((1 + X) ^ (r s) - 1) = (1 / X - r / ((1 + X) ^ r - 1)) +
r ((1 / ((1 + X) ^ r - 1) - s / ((1 + X) ^ (r s) - 1))`. -/
theorem binomialSmoothingSeries_mul {r s : R} (hr : IsUnit (algebraMap R A r))
    (hs : IsUnit (algebraMap R A s)) :
    binomialSmoothingSeries (r * s) (by rw [map_mul]; exact hr.mul hs) =
      binomialSmoothingSeries r hr +
        C (algebraMap R A r) * (binomialSmoothingSeries s hs).subst (binomialSeries A r - 1) := by
  have hg : HasSubst (binomialSeries A r - 1) := TauCeti.hasSubst_binomialSeries_sub_one r
  have hX := X_mul_binomialCyclotomicSeries (A := A) r
  have hr' := binomialSmoothingSeries_spec r hr
  have hs' := congrArg (subst (binomialSeries A r - 1)) (binomialSmoothingSeries_spec s hs)
  simp only [subst_mul hg, subst_sub hg, subst_X hg, subst_C, ← C_apply] at hs'
  rw [eq_comm, eq_binomialSmoothingSeries_iff, binomialCyclotomicSeries_mul, map_mul, map_mul]
  linear_combination (binomialCyclotomicSeries A s).subst (binomialSeries A r - 1) * hr' +
    C (algebraMap R A r) * hs' +
    C (algebraMap R A r) * (binomialCyclotomicSeries A s).subst (binomialSeries A r - 1) *
      (binomialSmoothingSeries s hs).subst (binomialSeries A r - 1) * hX

end Binomial

/-! ### Natural exponents

The coefficient recurrence and the constant coefficient of the smoothing series `F_a`, read off
from those of the binomial smoothing series at the integer exponent `a`. -/

section NatCast

variable [CommRing R]

/-- The coefficient recurrence of the smoothing series, the coefficientwise form of
`f_a F_a = ∑ₙ f_a[n + 1] Xⁿ`: `a F_a[n] = choose a (n + 2) - ∑_{i < n} choose a (n - i + 1) F_a[i]`.
It determines the coefficients of `F_a` one at a time, dividing only by the unit `a`. -/
theorem natCast_mul_coeff_smoothingSeries (a : ℕ) (ha : IsUnit (a : R)) (n : ℕ) :
    (a : R) * coeff n (smoothingSeries a ha) = (a.choose (n + 2) : R) -
      ∑ i ∈ range n, (a.choose (n - i + 1) : R) * coeff i (smoothingSeries a ha) := by
  rw [← binomialSmoothingSeries_natCast (R := ℤ) a (by simpa using ha)]
  simpa [Ring.choose_natCast] using
    algebraMap_mul_coeff_binomialSmoothingSeries (R := ℤ) (a : ℤ) (by simpa using ha) n

/-- The constant coefficient of the smoothing series satisfies `2 F_a[0] = a - 1`, with no
division by `2`. -/
theorem two_mul_constantCoeff_smoothingSeries (a : ℕ) (ha : IsUnit (a : R)) :
    2 * constantCoeff (smoothingSeries a ha) = a - 1 := by
  rw [← binomialSmoothingSeries_natCast (R := ℤ) a (by simpa using ha)]
  simpa using two_mul_constantCoeff_binomialSmoothingSeries (R := ℤ) (a : ℤ) (by simpa using ha)

/-- When `2` is a unit, the constant coefficient of the smoothing series is `(a - 1) / 2`. -/
theorem constantCoeff_smoothingSeries_of_isUnit_two (a : ℕ) (ha : IsUnit (a : R))
    (h2 : IsUnit (2 : R)) : constantCoeff (smoothingSeries a ha) = ↑h2.unit⁻¹ * (a - 1) := by
  rw [← two_mul_constantCoeff_smoothingSeries, ← mul_assoc, h2.val_inv_mul, one_mul]

end NatCast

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
