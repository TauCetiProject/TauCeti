/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.RingTheory.PowerSeries.CoeffProd
import Mathlib.Tactic.LinearCombination
-- Proof-only: monomials that are nonzerodivisors, and monomials as products.
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Trunc
-- Proof-only: units of power series.
import Mathlib.RingTheory.PowerSeries.Inverse
-- Proof-only: the multivariate statement, specialised to one variable.
import TauCeti.RingTheory.MvPowerSeries.Dvd
-- Proof-only: the Frobenius congruence for the expansion of a power series.
import Mathlib.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.MvPowerSeries.Expand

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
Divisibility by a power series `g` descends along a family of ring homomorphisms out of `R` which
detects divisibility by the constant coefficient of `g` and sends it to regular elements; for
instance divisibility by `X - C a`.

A power series is regular if its constant coefficient is. The difference
`(X + C c) ^ n - C c ^ n` is regular if `c` and the integer `n` are regular in `R`, since it is `X`
times a power series with constant coefficient `n c ^ (n - 1)`.

A power series is `X` times a unit exactly when its constant coefficient vanishes and its
coefficient of `X` is a unit. A power series is coprime to `X` exactly when its constant coefficient
is a unit.

If `σ` lifts the Frobenius of `R ⧸ p` and `g` is a series that can be substituted and is congruent
to `X ^ p` modulo `p`, then applying `σ` to the coefficients of `f` and substituting `g` gives
`f ^ p` modulo `p`.

This file also records basic unit facts for polynomial factors of formal power series with
constant term `1`: any polynomial factor `Q` of such a power series has unit constant term, and over
a field it has unit leading coefficient.

## Main results

* `PowerSeries.C_dvd_iff_dvd_coeff`: `C r ∣ f ↔ ∀ n, r ∣ coeff n f`.
* `PowerSeries.X_mul_C_dvd_iff`: `X * C r ∣ f` if and only if `constantCoeff f = 0` and `C r ∣ f`.
* `PowerSeries.dvd_coeff_mul_of_dvd_constantCoeff`: if `r` divides the constant coefficients of
  `f` and `g`, it divides the coefficients of `f * g` in degrees `0` and `1`.
* `PowerSeries.C_dvd_iff_map_mk_eq_zero`: `C r` divides `f` if and only if `f` vanishes in
  `(R ⧸ (r))⟦X⟧`.
* `PowerSeries.isSMulRegular_C_iff`: `C r` is a nonzerodivisor of `R⟦X⟧` if and only if `r` is
  one of `R`.
* `PowerSeries.isRegular_C_iff`, `PowerSeries.isRegular_natCast_iff`: over a commutative
  semiring, `C r` and a natural number `n` are regular in `R⟦X⟧` exactly when they are in `R`.
* `PowerSeries.X_mem_nonZeroDivisors`: `X` is a nonzerodivisor of `R⟦X⟧`.
* `PowerSeries.X_mul_C_mem_nonZeroDivisors_iff`: `X * C r` is a nonzerodivisor of `R⟦X⟧` if and
  only if `r` is one of `R`.
* `PowerSeries.associated_X_iff`: `f` is `X` times a unit if and only if `constantCoeff f = 0`
  and `coeff 1 f` is a unit.
* `PowerSeries.isCoprime_X_iff`: over a commutative ring, `f` is coprime to `X` if and only if
  `constantCoeff f` is a unit.
* `PowerSeries.isRegular_of_isRegular_constantCoeff`: `f` is regular if `constantCoeff f` is.
* `PowerSeries.isRegular_X_add_C_pow_sub_one`: `(X + C c) ^ n - 1` is regular if `c ^ m = 1` for a
  multiple `m` of `n` which is regular in `R`.
* `PowerSeries.dvd_of_forall_dvd_map`, `PowerSeries.X_sub_C_dvd_of_forall_X_sub_C_dvd_map`: descent
  of divisibility by a power series, and by `X - C a`.
* `PowerSeries.isUnit_coeff_zero_of_eq_coe_mul`: a polynomial factor of a power series with
  constant term `1` has unit constant term.
* `PowerSeries.isUnit_leadingCoeff_of_eq_coe_mul`: over a field, a polynomial factor of a power
  series with constant term `1` has unit leading coefficient.
* `PowerSeries.dvd_of_forall_eq_mul_add_mul`: divisibility by `u` of a family of power series that
  reproduces itself, up to multiples of `u`, after a factor with nilpotent constant
  coefficient is removed.
* `PowerSeries.sub_dvd_subst_sub_subst`: `a - b` divides `f (a) - f (b)`.
* `PowerSeries.natCast_dvd_pow_sub_subst_map`: if `σ` lifts the Frobenius of `R ⧸ p` and `g` can
  be substituted and is congruent to `X ^ p` modulo `p`, then `p ∣ f ^ p - (σ f)(g)`.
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

/-- `X * C r` divides `f` if and only if the constant coefficient of `f` vanishes and `C r`
divides `f`. -/
theorem X_mul_C_dvd_iff {r : R} {f : R⟦X⟧} : X * C r ∣ f ↔ constantCoeff f = 0 ∧ C r ∣ f := by
  refine ⟨fun h ↦ ⟨X_dvd_iff.1 (dvd_of_mul_right_dvd h), ?_⟩, fun ⟨h₀, h⟩ ↦ ?_⟩
  · rw [X_mul] at h
    exact dvd_of_mul_right_dvd h
  obtain ⟨g, rfl⟩ := X_dvd_iff.2 h₀
  refine mul_dvd_mul_left X ((C_dvd_iff_dvd_coeff r g).2 fun n ↦ ?_)
  simpa [coeff_succ_X_mul] using (C_dvd_iff_dvd_coeff r _).1 h (n + 1)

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

variable (R) in
/-- The variable is a nonzerodivisor of `R⟦X⟧`, for every semiring `R`. -/
theorem X_mem_nonZeroDivisors : (X : R⟦X⟧) ∈ nonZeroDivisors R⟦X⟧ :=
  -- `PowerSeries.X` is by definition the variable of the power series in variables from `Unit`.
  MvPowerSeries.X_mem_nonZeroDivisors

/-- `X * C r` is a nonzerodivisor of `R⟦X⟧` if and only if `r` is one of `R`. -/
theorem X_mul_C_mem_nonZeroDivisors_iff {r : R} :
    X * C r ∈ nonZeroDivisors R⟦X⟧ ↔ r ∈ nonZeroDivisors R := by
  rw [X_mul, ← pow_one X, ← monomial_eq_C_mul_X_pow]
  exact MvPowerSeries.monomial_mem_nonZeroDivisors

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
  -- `R⟦X⟧` is by definition the ring of power series in the variables indexed by `Unit`.
  isRegular_iff_mem_nonZeroDivisors.2 <|
    MvPowerSeries.mem_nonZeroDivisors_of_constantCoeff hf.mem_nonZeroDivisors

/-- The difference `(X + C c) ^ n - C c ^ n` is regular if `c` and the integer `n` are regular in
`R`. -/
theorem isRegular_X_add_C_pow_sub_C_pow {c : R} {n : ℕ} (hn : IsRegular (n : R))
    (hc : IsRegular c) : IsRegular ((X + C c : R⟦X⟧) ^ n - C c ^ n) := by
  have hX : IsRegular (X : R⟦X⟧) := ⟨X_mul_injective, mul_X_injective⟩
  have hcomm : Commute (X + C c : R⟦X⟧) (C c) := (commute_X _).symm.add_left (.refl _)
  rw [← hcomm.mul_geom_sum₂ n, add_sub_cancel_right]
  refine hX.mul (isRegular_of_isRegular_constantCoeff ?_)
  have h : constantCoeff (∑ i ∈ Finset.range n, (X + C c : R⟦X⟧) ^ i * C c ^ (n - 1 - i)) =
      n * c ^ (n - 1) := by
    simpa using geom_sum₂_self c n
  rw [h]
  exact hn.mul (hc.pow _)

/-- If `c ^ m = 1` for a natural number `m` which is regular in `R`, the power series
`(X + C c) ^ n - 1` is regular for every divisor `n` of `m`. -/
theorem isRegular_X_add_C_pow_sub_one {c : R} {n m : ℕ} (hc : c ^ m = 1) (hm : IsRegular (m : R))
    (hnm : n ∣ m) : IsRegular ((X + C c : R⟦X⟧) ^ n - 1) := by
  obtain rfl | h0 := eq_or_ne m 0
  · -- If `0` is regular, the ring is trivial.
    rw [Nat.cast_zero] at hm
    have := hm.subsingleton
    exact ⟨Function.injective_of_subsingleton _, Function.injective_of_subsingleton _⟩
  obtain ⟨k, rfl⟩ := hnm
  have h := isRegular_X_add_C_pow_sub_C_pow hm (IsUnit.of_pow_eq_one hc h0).isRegular
  rw [← map_pow, hc, map_one, pow_mul] at h
  exact ⟨.of_mul (geom_sum_mul ((X + C c : R⟦X⟧) ^ n) k ▸ h.left),
    .of_mul (mul_geom_sum ((X + C c : R⟦X⟧) ^ n) k ▸ h.right)⟩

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

/-- The coefficient of `X ^ k` in a product, with the term of the constant coefficient of the left
factor split off. -/
private theorem coeff_mul_eq_constantCoeff_mul_add {R : Type*} [Ring R] (g v : R⟦X⟧) (k : ℕ) :
    coeff k (g * v) =
      constantCoeff g * coeff k v + ∑ i : Fin k, coeff (k - i) g * coeff (i : ℕ) v := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ coeff a g * coeff b v),
    ← Finset.sum_range_reflect, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range, add_comm]
  simp only [Nat.succ_sub_one, tsub_self, tsub_zero, coeff_zero_eq_constantCoeff_apply]
  exact congrArg _ (Finset.sum_congr rfl fun x _ ↦ by rw [Nat.sub_sub_self x.isLt.le])

/-- The coefficients of the quotient in `dvd_of_forall_dvd_map`, found one after the other: `s` is a
choice of quotients by the constant coefficient of `g`. -/
private noncomputable def dvdQuotientCoeff {R : Type*} [Ring R] (s : R → R) (f g : R⟦X⟧) :
    ℕ → R
  | k => s (coeff k f - ∑ i : Fin k, coeff (k - i) g * dvdQuotientCoeff s f g i)
decreasing_by exact i.isLt

/-- **Descent of a factor.** Let `j i : R →+* B i` be ring homomorphisms which send the constant
coefficient of a power series `g` to left regular elements and detect divisibility by it. If the
image of `g` divides the image of a power series `f` in `(B i)⟦X⟧` for every `i`, then `g` divides
`f`. -/
theorem dvd_of_forall_dvd_map {R ι : Type*} {B : ι → Type*} [Ring R] [∀ i, Ring (B i)]
    (j : ∀ i, R →+* B i) {g f : R⟦X⟧} (ha : ∀ i, IsLeftRegular (j i (constantCoeff g)))
    (hdvd : ∀ b, (∀ i, j i (constantCoeff g) ∣ j i b) → constantCoeff g ∣ b)
    (h : ∀ i, map (j i) g ∣ map (j i) f) : g ∣ f := by
  choose u hu using h
  choose! s hs using hdvd
  let b := dvdQuotientCoeff s f g
  -- The `k`-th coefficient of `f`, minus the contribution of the earlier coefficients of `b`.
  let e (k : ℕ) := coeff k f - ∑ i : Fin k, coeff (k - i) g * b i
  have hb (k : ℕ) : b k = s (e k) := by
    simp only [b, e]
    rw [dvdQuotientCoeff]
  -- The coefficients of `b` are mapped to those of the quotients `u i`.
  have key (k : ℕ) : e k = constantCoeff g * b k ∧ ∀ i, j i (b k) = coeff k (u i) := by
    induction k using Nat.strong_induction_on with | _ k ih => ?_
    have he (i : ι) : j i (e k) = j i (constantCoeff g) * coeff k (u i) := by
      have hk := congrArg (coeff k) (hu i)
      rw [coeff_map, coeff_mul_eq_constantCoeff_mul_add, ← coeff_zero_eq_constantCoeff_apply,
        coeff_map, coeff_zero_eq_constantCoeff_apply] at hk
      simp only [e, map_sub, map_sum, map_mul, hk, ← coeff_map, (ih _ (Fin.isLt _)).2]
      abel
    have hek : e k = constantCoeff g * b k := hb k ▸ hs (e k) fun i ↦ ⟨_, he i⟩
    exact ⟨hek, fun i ↦ ha i (by dsimp only; rw [← map_mul, ← hek, he])⟩
  refine ⟨mk b, ext fun k ↦ ?_⟩
  rw [coeff_mul_eq_constantCoeff_mul_add, coeff_mk, ← (key k).1]
  simp [e]

/-- **Descent of a linear factor.** Let `j i : R →+* B i` be ring homomorphisms which send `a` to
left regular elements and detect divisibility by `a`. If `X - C (j i a)` divides the image of a
power series `f` in `(B i)⟦X⟧` for every `i`, then `X - C a` divides `f`. -/
theorem X_sub_C_dvd_of_forall_X_sub_C_dvd_map {R ι : Type*} {B : ι → Type*} [Ring R]
    [∀ i, Ring (B i)] (j : ∀ i, R →+* B i) {a : R} (ha : ∀ i, IsLeftRegular (j i a))
    (hdvd : ∀ b, (∀ i, j i a ∣ j i b) → a ∣ b) {f : R⟦X⟧}
    (h : ∀ i, X - C (j i a) ∣ map (j i) f) : X - C a ∣ f := by
  refine dvd_of_forall_dvd_map j (fun i x y hxy ↦ ha i ?_) (fun b hb ↦ ?_) fun i ↦ ?_
  · simpa using hxy
  · simpa using hdvd b fun i ↦ by simpa using hb i
  · simpa using h i

end LinearFactor

section Iterate

section CommSemiring

variable {R σ : Type*} [CommSemiring R] {u b : R⟦X⟧} {val c : σ → R⟦X⟧} {next : σ → σ}

/-- Iterating the relation `val s = u * c s + b * val (next s)` `k` times. -/
private theorem eq_mul_sum_add_pow_mul (h : ∀ s, val s = u * c s + b * val (next s)) (k : ℕ)
    (s : σ) :
    val s = u * ∑ i ∈ Finset.range k, b ^ i * c (next^[i] s) + b ^ k * val (next^[k] s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Finset.sum_range_succ]
    conv_lhs => rw [ih, h (next^[k] s)]
    ring

/-- The case of `dvd_of_forall_eq_mul_add_mul` in which `b` has zero constant coefficient. -/
private theorem dvd_of_forall_eq_mul_add_mul_of_X_dvd (hb : X ∣ b)
    (h : ∀ s, val s = u * c s + b * val (next s)) (s : σ) : u ∣ val s := by
  -- The coefficient of `X ^ n` in the quotient is that of the partial sum `S (n + 1)`.
  let S (k : ℕ) : R⟦X⟧ := ∑ i ∈ Finset.range k, b ^ i * c (next^[i] s)
  have hb' {n i : ℕ} (hi : n < i) (g : R⟦X⟧) : coeff n (b ^ i * g) = 0 :=
    X_pow_dvd_iff.1 ((pow_dvd_pow_of_dvd hb i).mul_right g) n hi
  have hS {n k : ℕ} (hn : n < k) : coeff n (S k) = coeff n (S (n + 1)) := by
    simp only [S]
    rw [← Finset.sum_range_add_sum_Ico _ hn, map_add, map_sum (coeff n) _ (Finset.Ico _ _),
      Finset.sum_eq_zero fun i hi ↦ hb' (Finset.mem_Ico.1 hi).1 _, add_zero]
  refine ⟨mk fun n ↦ coeff n (S (n + 1)), ext fun n ↦ ?_⟩
  rw [eq_mul_sum_add_pow_mul h (n + 1) s, map_add, hb' n.lt_succ_self, add_zero, coeff_mul,
    coeff_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hle : ij.2 < n + 1 := by have := Finset.mem_antidiagonal.1 hij; omega
  rw [coeff_mk, ← hS hle]

/-- **Divisibility by iteration.** Let `b` have nilpotent constant coefficient. If a family of power
series `val s` satisfies `val s = u * c s + b * val (next s)` for a self-map `next` of the index
type, then `u` divides every `val s`: the quotient is the convergent sum
`∑ i, b ^ i * c (next^[i] s)`. -/
theorem dvd_of_forall_eq_mul_add_mul (hb : IsNilpotent (constantCoeff b))
    (h : ∀ s, val s = u * c s + b * val (next s)) (s : σ) : u ∣ val s := by
  obtain ⟨m, hm⟩ := hb
  exact dvd_of_forall_eq_mul_add_mul_of_X_dvd (X_dvd_iff.2 (by rw [map_pow, hm]))
    (eq_mul_sum_add_pow_mul h m) s

end CommSemiring

/-- Two series substituted into a power series `f` give values which differ by a multiple of
their difference: `a - b` divides `f (a) - f (b)`. This is the power series form of
`Polynomial.sub_dvd_eval_sub`. -/
theorem sub_dvd_subst_sub_subst {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {a b : S⟦X⟧} (ha : HasSubst a) (hb : HasSubst b) (f : R⟦X⟧) :
    a - b ∣ f.subst a - f.subst b := by
  refine dvd_of_forall_eq_mul_add_mul hb
    (val := fun f : R⟦X⟧ ↦ f.subst a - f.subst b)
    (next := fun f ↦ mk fun n ↦ coeff (n + 1) f)
    (c := fun f ↦ (mk fun n ↦ coeff (n + 1) f).subst a) (fun f ↦ ?_) f
  have h := eq_X_mul_shift_add_const f
  have hfa := congrArg (substAlgHom ha) h
  have hfb := congrArg (substAlgHom hb) h
  simp only [map_add, map_mul, substAlgHom_X, ← algebraMap_eq, AlgHom.commutes] at hfa hfb
  simp only [coe_substAlgHom] at hfa hfb
  linear_combination hfa - hfb

end Iterate

/-- **Substitutions congruent to the `p`-th power map.** Let `σ` lift the Frobenius of `R ⧸ p`,
that is `p ∣ σ r - r ^ p` for every `r`, and let `g` be a series that can be substituted, for
instance one with constant coefficient zero, congruent to `X ^ p` modulo `p`. Then `f ^ p` is
congruent modulo `p` to `(σ f)(g)`, the series obtained by applying `σ` to the coefficients of `f`
and substituting `g`.

The Frobenius substitution is the case `σ = id`, `g = (1 + X) ^ p - 1`
(`PowerSeries.natCast_dvd_pow_sub_frobeniusSubst`). Another case is `g = (X + C ζ) ^ p - C ζ ^ p`,
which takes the expansion around `ζ ^ p` of a function of `q` to the expansion around `ζ` of the
same function at `q ^ p`. -/
theorem natCast_dvd_pow_sub_subst_map {R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime]
    {σ : R →+* R} (hσ : ∀ r, (p : R) ∣ σ r - r ^ p) {g : R⟦X⟧}
    (hgs : HasSubst g) (hg : (p : R⟦X⟧) ∣ g - X ^ p) (f : R⟦X⟧) :
    (p : R⟦X⟧) ∣ f ^ p - (map σ f).subst g := by
  -- `f ^ p ≡ (σ f)(X ^ p)`, the Frobenius congruence for the lift `σ`.
  have h₁ : (p : R⟦X⟧) ∣ f ^ p - expand p hp.out.ne_zero (map σ f) := by
    have h := MvPowerSeries.natCast_dvd_pow_sub_expand_map (σ := Unit) 1 (φ := σ)
      (by simpa using hσ) f
    simp only [pow_one] at h
    -- `PowerSeries.expand` is by definition `MvPowerSeries.expand` in one variable.
    exact h
  -- `(σ f)(g) ≡ (σ f)(X ^ p)`, since `g ≡ X ^ p`.
  have h₂ := hg.trans (sub_dvd_subst_sub_subst hgs (HasSubst.X_pow hp.out.ne_zero) (map σ f))
  rw [← expand_apply p hp.out.ne_zero] at h₂
  simpa using dvd_sub h₁ h₂

end PowerSeries
