/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Algebra.Regular.Basic
import TauCeti.RingTheory.PowerSeries.CoeffProd
import Mathlib.Tactic.LinearCombination
-- Proof-only: units of power series.
import Mathlib.RingTheory.PowerSeries.Inverse
-- Proof-only: the multivariate statement, specialised to one variable.
import TauCeti.RingTheory.MvPowerSeries.Dvd

/-!
# Divisibility of power series by constants and polynomial factors

A constant power series `C r` divides `f` exactly when `r` divides every coefficient of `f`. This
is the power-series form of Mathlib's `Polynomial.C_dvd_iff_dvd_coeff` and
`MvPolynomial.C_dvd_iff_dvd_coeff`, and the one-variable case of
`MvPowerSeries.C_dvd_iff_dvd_coeff`.

It is the step that removes a common power of a uniformiser from the coefficients of a power
series over a discrete valuation ring before applying Weierstrass preparation.

Over a commutative ring, `C r` divides `f` exactly when `f` vanishes in `(R ⧸ (r))⟦X⟧`.
Multiplication by `C r` is injective exactly when multiplication by `r` is.

The linear factor `X - C a` divides `X ^ n` exactly when the principal ideals of `a ^ n`
and `a ^ (n + 1)` coincide. In the Jacobson radical this reduces to `a ^ n = 0`.
Divisibility by `X - C a` descends along a family of ring homomorphisms out of `R` which detects
divisibility by `a` and sends `a` to regular elements.

A power series is regular if its constant coefficient is. The difference
`(C c + X) ^ n - C c ^ n` is regular if `c` and the integer `n` are regular in `R`, since it is `X`
times a power series with constant coefficient `n c ^ (n - 1)`.

A power series is `X` times a unit exactly when its constant coefficient vanishes and its
coefficient of `X` is a unit. A power series is coprime to `X` exactly when its constant coefficient
is a unit.

This file also records basic unit facts for polynomial factors of formal power series with
constant term `1`: any polynomial factor `Q` of such a power series has unit constant term, and over
a field it has unit leading coefficient.

## Main results

* `PowerSeries.C_dvd_iff_dvd_coeff`: `C r ∣ f ↔ ∀ n, r ∣ coeff n f`.
* `PowerSeries.dvd_coeff_mul_of_dvd_constantCoeff`: if `r` divides the constant coefficients of
  `f` and `g`, it divides the coefficients of `f * g` in degrees `0` and `1`.
* `PowerSeries.C_dvd_iff_map_mk_eq_zero`: `C r` divides `f` if and only if `f` vanishes in
  `(R ⧸ (r))⟦X⟧`.
* `PowerSeries.isSMulRegular_C_iff`: `C r` is a nonzerodivisor of `R⟦X⟧` if and only if `r` is
  one of `R`.
* `PowerSeries.isRegular_C_iff`, `PowerSeries.isRegular_natCast_iff`: over a commutative
  semiring, `C r` and a natural number `n` are regular in `R⟦X⟧` exactly when they are in `R`.
* `PowerSeries.associated_X_iff`: `f` is `X` times a unit if and only if `constantCoeff f = 0`
  and `coeff 1 f` is a unit.
* `PowerSeries.isCoprime_X_iff`: over a commutative ring, `f` is coprime to `X` if and only if
  `constantCoeff f` is a unit.
* `PowerSeries.isRegular_of_isRegular_constantCoeff`: `f` is regular if `constantCoeff f` is.
* `PowerSeries.isRegular_C_add_X_pow_sub_one`: `(C c + X) ^ n - 1` is regular if `c ^ m = 1` for a
  multiple `m` of `n` which is regular in `R`.
* `PowerSeries.X_sub_C_dvd_of_forall_X_sub_C_dvd_map`: descent of divisibility by `X - C a`.
* `PowerSeries.isUnit_coeff_zero_of_eq_coe_mul`: a polynomial factor of a power series with
  constant term `1` has unit constant term.
* `PowerSeries.isUnit_leadingCoeff_of_eq_coe_mul`: over a field, a polynomial factor of a power
  series with constant term `1` has unit leading coefficient.
-/

public section

namespace PowerSeries

section ConstDvd

variable {R : Type*} [Semiring R]

/-- A constant power series `C r` divides `f` if and only if `r` divides every coefficient
of `f`. -/
theorem C_dvd_iff_dvd_coeff (r : R) (f : R⟦X⟧) : C r ∣ f ↔ ∀ n, r ∣ coeff n f := by
  rw [C_apply, MvPowerSeries.C_dvd_iff_dvd_coeff]
  refine ⟨fun h n ↦ ?_, fun h d ↦ ?_⟩
  · rw [coeff_def Finsupp.single_eq_same]
    exact h _
  · rw [← coeff_def (s := d) (n := d ()) rfl]
    exact h (d ())

/-- If `r` divides the constant coefficients of `f` and `g`, it divides the coefficients of
`f * g` in degrees `0` and `1`. -/
theorem dvd_coeff_mul_of_dvd_constantCoeff {R : Type*} [CommSemiring R] {r : R} {f g : R⟦X⟧}
    (hf : r ∣ constantCoeff f) (hg : r ∣ constantCoeff g) {n : ℕ} (hn : n < 2) :
    r ∣ coeff n (f * g) := by
  rw [coeff_mul]
  refine Finset.dvd_sum fun p hp ↦ ?_
  obtain h | h : p.1 = 0 ∨ p.2 = 0 := by rw [Finset.mem_antidiagonal] at hp; omega
  · rw [h, coeff_zero_eq_constantCoeff_apply]
    exact hf.mul_right _
  · rw [h, coeff_zero_eq_constantCoeff_apply]
    exact hg.mul_left _

/-- Multiplication by a constant series `C r` is injective if and only if multiplication by `r`
is. -/
@[simp]
theorem isSMulRegular_C_iff {r : R} : IsSMulRegular R⟦X⟧ (C r) ↔ IsSMulRegular R r := by
  refine ⟨fun h a b hab ↦ C_injective (h ?_), fun h f g hfg ↦ ext fun n ↦ h ?_⟩
  · simpa only [smul_eq_mul, ← map_mul] using congrArg C hab
  · simpa only [smul_eq_mul, coeff_C_mul] using congrArg (coeff n) hfg

/-- Over a commutative semiring, a constant series `C r` is a nonzerodivisor of `R⟦X⟧` if and
only if `r` is one of `R`. -/
theorem isRegular_C_iff {R : Type*} [CommSemiring R] {r : R} :
    IsRegular (C r : R⟦X⟧) ↔ IsRegular r := by
  rw [← isLeftRegular_iff_isRegular, ← isLeftRegular_iff_isRegular, isLeftRegular_iff,
    isLeftRegular_iff, isSMulRegular_C_iff]

/-- Over a commutative semiring, a natural number `n` is a nonzerodivisor of `R⟦X⟧` if and only
if it is one of `R`. -/
theorem isRegular_natCast_iff {R : Type*} [CommSemiring R] {n : ℕ} :
    IsRegular (n : R⟦X⟧) ↔ IsRegular (n : R) := by
  rw [← map_natCast C, isRegular_C_iff]

/-- A constant series `C r` divides `f` if and only if `f` vanishes modulo `r`. -/
theorem C_dvd_iff_map_mk_eq_zero {R : Type*} [CommRing R] {r : R} {f : R⟦X⟧} :
    C r ∣ f ↔ map (Ideal.Quotient.mk (Ideal.span {r})) f = 0 := by
  simp [C_dvd_iff_dvd_coeff, PowerSeries.ext_iff, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]

end ConstDvd

section AssociatedX

variable {R : Type*} [Ring R]

/-- A power series is `X` times a unit exactly when its constant coefficient vanishes and its
coefficient of `X` is a unit. -/
theorem associated_X_iff {f : R⟦X⟧} :
    Associated X f ↔ constantCoeff f = 0 ∧ IsUnit (coeff 1 f) := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
  · rw [← hu, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, ← isUnit_iff_constantCoeff]
    exact ⟨by simp, u.isUnit⟩
  · obtain ⟨w, rfl⟩ := X_dvd_iff.2 h0
    rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, ← isUnit_iff_constantCoeff] at h1
    exact associated_mul_unit_right X w h1

end AssociatedX

/-- A power series over a commutative ring is coprime to `X` exactly when its constant coefficient
is a unit. -/
@[simp]
theorem isCoprime_X_iff {R : Type*} [CommRing R] {f : R⟦X⟧} :
    IsCoprime X f ↔ IsUnit (constantCoeff f) := by
  refine ⟨fun ⟨p, q, h⟩ ↦ .of_mul_eq_one_right (constantCoeff q) ?_,
    fun h ↦ isCoprime_one_right.of_isCoprime_of_dvd_right <|
      isUnit_iff_dvd_one.mp (isUnit_iff_constantCoeff.mpr h)⟩
  simpa using congrArg constantCoeff h

section Regular

variable {R : Type*} [Ring R]

/-- A power series over a ring is regular if its constant coefficient is. -/
theorem isRegular_of_isRegular_constantCoeff {f : R⟦X⟧} (hf : IsRegular (constantCoeff f)) :
    IsRegular f :=
  isRegular_iff_mem_nonZeroDivisors.2 <|
    MvPowerSeries.mem_nonZeroDivisors_of_constantCoeff hf.mem_nonZeroDivisors

/-- The difference `(C c + X) ^ n - C c ^ n` is regular if `c` and the integer `n` are regular in
`R`: it is `X` times a power series with constant coefficient `n c ^ (n - 1)`. -/
theorem isRegular_C_add_X_pow_sub_C_pow {c : R} {n : ℕ} (hn : IsRegular (n : R))
    (hc : IsRegular c) : IsRegular ((C c + X : R⟦X⟧) ^ n - C c ^ n) := by
  have hX : IsRegular (X : R⟦X⟧) :=
    isRegular_iff_mem_nonZeroDivisors.2 MvPowerSeries.X_mem_nonZeroDivisors
  have hcomm : Commute (C c + X : R⟦X⟧) (C c) := (Commute.refl _).add_left (commute_X _).symm
  rw [← hcomm.mul_geom_sum₂ n, add_sub_cancel_left]
  refine hX.mul (isRegular_of_isRegular_constantCoeff ?_)
  have h : constantCoeff (∑ i ∈ Finset.range n, (C c + X : R⟦X⟧) ^ i * C c ^ (n - 1 - i)) =
      n * c ^ (n - 1) := by
    simpa using geom_sum₂_self c n
  rw [h]
  exact hn.mul (hc.pow _)

/-- If `c ^ m = 1` for a natural number `m` which is regular in `R`, the power series
`(C c + X) ^ n - 1` is regular for every divisor `n` of `m`. -/
theorem isRegular_C_add_X_pow_sub_one {c : R} {n m : ℕ} (hc : c ^ m = 1) (hm : IsRegular (m : R))
    (hnm : n ∣ m) : IsRegular ((C c + X : R⟦X⟧) ^ n - 1) := by
  obtain rfl | h0 := eq_or_ne m 0
  · -- If `0` is regular, the ring is trivial.
    rw [Nat.cast_zero] at hm
    have := hm.subsingleton
    exact ⟨Function.injective_of_subsingleton _, Function.injective_of_subsingleton _⟩
  obtain ⟨k, rfl⟩ := hnm
  have h := isRegular_C_add_X_pow_sub_C_pow hm (IsUnit.of_pow_eq_one hc h0).isRegular
  rw [← map_pow, hc, map_one, pow_mul] at h
  exact ⟨.of_mul (geom_sum_mul ((C c + X : R⟦X⟧) ^ n) k ▸ h.left),
    .of_mul (mul_geom_sum ((C c + X : R⟦X⟧) ^ n) k ▸ h.right)⟩

end Regular

section PolynomialFactor

/-- If a power series with constant term `1` factors as `Q * S` with `Q` a polynomial, then `Q`
has unit constant term. -/
theorem isUnit_coeff_zero_of_eq_coe_mul {R : Type*} [CommSemiring R] {u_series : R⟦X⟧}
    (hu0 : constantCoeff u_series = 1) {Q : Polynomial R} {S : R⟦X⟧}
    (hQS : u_series = (Q : R⟦X⟧) * S) : IsUnit (Q.coeff 0) := by
  refine IsUnit.of_mul_eq_one (constantCoeff S) ?_
  have h0 := congrArg constantCoeff hQS
  simpa [hu0] using h0.symm

/-- Over a field, a polynomial factor of a power series with constant term `1` has unit leading
coefficient. -/
theorem isUnit_leadingCoeff_of_eq_coe_mul {K : Type*} [Field K] {u_series : K⟦X⟧}
    (hu0 : constantCoeff u_series = 1) {Q : Polynomial K} {S : K⟦X⟧}
    (hQS : u_series = (Q : K⟦X⟧) * S) : IsUnit Q.leadingCoeff :=
  (Polynomial.leadingCoeff_ne_zero.mpr fun h ↦ by
    simpa [h] using isUnit_coeff_zero_of_eq_coe_mul hu0 hQS).isUnit

end PolynomialFactor

section LinearFactor

variable {R : Type*} [CommRing R]

/-- A linear factor divides a power of the variable exactly when the corresponding
two consecutive powers of the parameter generate the same ideal. -/
theorem X_sub_C_dvd_X_pow_iff (a : R) (n : ℕ) :
    X - C a ∣ X ^ n ↔ a ^ (n + 1) ∣ a ^ n := by
  have he := sub_dvd_pow_sub_pow X (C a) n
  have hd : X - C a ∣ X ^ n ↔ X - C a ∣ C (a ^ n) := by
    rw [map_pow]
    exact dvd_iff_dvd_of_dvd_sub he
  rw [hd, pow_succ]
  constructor
  · rintro ⟨f, hf⟩
    have hc : a ^ n = -(a * constantCoeff f) := by simpa using congrArg constantCoeff hf
    have hs (k : ℕ) : coeff k f = a * coeff (k + 1) f := by
      have hh := congrArg (coeff (k + 1)) hf
      rw [coeff_succ_X_sub_C_mul, coeff_C, ite_eq_right (by omega)] at hh
      exact sub_eq_zero.mp hh.symm
    have hh (k : ℕ) : coeff 0 f = a ^ k * coeff k f := by
      induction k with
      | zero => simp
      | succ k ih => rw [ih, pow_succ, mul_assoc, ← hs]
    rw [← coeff_zero_eq_constantCoeff_apply, hh n] at hc
    exact ⟨-(coeff n f), hc.trans (by rw [mul_neg, ← mul_assoc, mul_comm a])⟩
  · rintro ⟨b, hb⟩
    have hu : IsUnit (C b * X - 1) := by simp [isUnit_iff_constantCoeff]
    rw [← hu.dvd_mul_right]
    refine ⟨C (a ^ n * b), ?_⟩
    have he : C (a ^ n) * C a * C b = C (a ^ n) := by rw [← map_mul, ← map_mul, ← hb]
    rw [map_mul]
    linear_combination he

/-- For `a` in the Jacobson radical, `X - C a` divides `X ^ n` exactly when `a ^ n = 0`. -/
theorem X_sub_C_dvd_X_pow_iff_of_mem_jacobson {a : R} (ha : a ∈ Ring.jacobson R) (n : ℕ) :
    X - C a ∣ X ^ n ↔ a ^ n = 0 := by
  rw [X_sub_C_dvd_X_pow_iff, pow_succ]
  constructor
  · rintro ⟨b, hb⟩
    apply (Ring.mem_jacobson_iff.mp ha (-b)).mul_right_cancel
    linear_combination hb
  · intro h
    rw [h]
    exact dvd_zero _

/-- **Descent of a linear factor.** Let `j i : R →+* B i` be ring homomorphisms which send `a` to
left regular elements and detect divisibility by `a`. If `X - C (j i a)` divides the image of a
power series `f` in `(B i)⟦X⟧` for every `i`, then `X - C a` divides `f`. -/
theorem X_sub_C_dvd_of_forall_X_sub_C_dvd_map {R ι : Type*} {B : ι → Type*} [Ring R]
    [∀ i, Ring (B i)] (j : ∀ i, R →+* B i) {a : R} (ha : ∀ i, IsLeftRegular (j i a))
    (hdvd : ∀ b, (∀ i, j i a ∣ j i b) → a ∣ b) {f : R⟦X⟧}
    (h : ∀ i, X - C (j i a) ∣ map (j i) f) : X - C a ∣ f := by
  choose g hg using h
  choose! s hs using hdvd
  have hg0 (i) : j i (coeff 0 f) = j i a * -coeff 0 (g i) := by
    simpa using congrArg (coeff 0) (hg i)
  have hgs (i) (k : ℕ) : j i (coeff (k + 1) f) = coeff k (g i) - j i a * coeff (k + 1) (g i) := by
    simpa [coeff_succ_X_sub_C_mul] using congrArg (coeff (k + 1)) (hg i)
  -- The coefficients of the quotient, found one after the other.
  let b : ℕ → R := fun k ↦ Nat.rec (-s (coeff 0 f)) (fun k b ↦ s (b - coeff (k + 1) f)) k
  have hb0 : coeff 0 f = a * -b 0 := by
    simpa [b] using hs (coeff 0 f) fun i ↦ ⟨_, hg0 i⟩
  have hb (k : ℕ) : (∀ i, j i (b k) = coeff k (g i)) ∧ b k - coeff (k + 1) f = a * b (k + 1) := by
    have hstep (k : ℕ) (h : ∀ i, j i (b k) = coeff k (g i)) :
        b k - coeff (k + 1) f = a * b (k + 1) :=
      hs _ fun i ↦ ⟨coeff (k + 1) (g i), by rw [map_sub, h, hgs, sub_sub_cancel]⟩
    induction k with
    | zero =>
      have h0 (i) : j i (b 0) = coeff 0 (g i) := ha i <| by
        have := hg0 i
        rw [hb0] at this
        simpa using this
      exact ⟨h0, hstep 0 h0⟩
    | succ k ih =>
      have h1 (i) : j i (b (k + 1)) = coeff (k + 1) (g i) := ha i <| by
        have := congrArg (j i) ih.2
        rw [map_sub, ih.1, hgs, map_mul] at this
        simpa using this.symm
      exact ⟨h1, hstep (k + 1) h1⟩
  refine ⟨mk b, ext fun k ↦ ?_⟩
  cases k with
  | zero => simpa using hb0
  | succ k => rw [coeff_succ_X_sub_C_mul, coeff_mk, coeff_mk, ← (hb k).2, sub_sub_cancel]

end LinearFactor

end PowerSeries
