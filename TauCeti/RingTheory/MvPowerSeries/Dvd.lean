/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Regular.SMul
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPowerSeries.Ideal
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Divisibility of multivariate power series by constants

A constant power series `C r` divides `f` exactly when `r` divides every coefficient of `f`. This
is the multivariate form of `PowerSeries.C_dvd_iff_dvd_coeff`, and the power-series form of
Mathlib's `MvPolynomial.C_dvd_iff_dvd_coeff`; the quotient is assembled from the infinitely many
coefficient quotients at once.

It turns a congruence of power series that holds coefficientwise modulo `r`, for instance one
proved after reducing the coefficients modulo `r`, into divisibility in the power series ring,
where it can be raised to powers.

Reducing modulo `r` identifies `MvPowerSeries σ R ⧸ (C r)` with `MvPowerSeries σ (R ⧸ (r))`,
so `C r` is a prime element exactly when `r` is, as in one variable (`PowerSeries.prime_C_iff`).

## Main results

* `MvPowerSeries.C_dvd_iff_dvd_coeff`: `C r ∣ f ↔ ∀ d, r ∣ coeff d f`.
* `MvPowerSeries.C_dvd_of_map_mk_eq_zero_of_prime`: when `π ∣ p` for a prime `p`, prove
  `C π ∣ f` by showing that `f` vanishes modulo `π` in characteristic `p`.
* `MvPowerSeries.prime_C_iff`: `C r` is prime in `MvPowerSeries σ R` if and only if `r` is prime
  in `R`.
* `MvPowerSeries.isSMulRegular_C_iff`: multiplication by `C r` is injective if and only if
  multiplication by `r` is.
* `MvPowerSeries.isRegular_C_iff`, `MvPowerSeries.isRegular_natCast_iff`: `C r` and a natural
  number `n` are regular exactly when they are in `R`.
* `MvPowerSeries.X_dvd_C_iff`: a variable divides a constant `C r` only when `r = 0`.
* `MvPowerSeries.isUnit_C_add_X_iff`: `C r + X i` is a unit if and only if `r` is.
-/

public section

namespace MvPowerSeries

variable {σ R : Type*} [Semiring R]

/-- A constant power series `C r` divides `f` if and only if `r` divides every coefficient
of `f`. -/
theorem C_dvd_iff_dvd_coeff (r : R) (f : MvPowerSeries σ R) :
    C r ∣ f ↔ ∀ d, r ∣ coeff d f := by
  constructor
  · rintro ⟨g, rfl⟩ d
    rw [coeff_C_mul]
    exact dvd_mul_right r _
  · intro h
    choose c hc using h
    -- a power series is its coefficient function
    let g : MvPowerSeries σ R := c
    exact ⟨g, ext fun d ↦ by rw [coeff_C_mul, hc, coeff_apply]⟩

/-- For `π ∣ p` with `p` prime, a series is divisible by `C π` if it vanishes modulo `π`
under the assumption that the quotient has characteristic `p`. If `π` is a unit, divisibility
is automatic, even though the quotient need not have characteristic `p`. -/
theorem C_dvd_of_map_mk_eq_zero_of_prime {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime)
    {π : A} (hπ : π ∣ (p : A)) {f : MvPowerSeries σ A}
    (h : ∀ [CharP (A ⧸ Ideal.span {π}) p], f.map (Ideal.Quotient.mk (Ideal.span {π})) = 0) :
    C π ∣ f := by
  by_cases hu : IsUnit π
  · exact (hu.map C).dvd
  let I : Ideal A := Ideal.span {π}
  let q := Ideal.Quotient.mk I
  have hzero (x : A) : q x = 0 ↔ π ∣ x :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  let : Nontrivial (A ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (fun hi ↦ hu (Ideal.span_singleton_eq_top.mp hi))
  let : CharP (A ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast q, hzero]
    exact hπ)
  refine (C_dvd_iff_dvd_coeff π f).mpr fun d ↦ (hzero _).mp ?_
  rw [← coeff_map, h, map_zero]

/-- A constant power series `C r` is a prime element of `MvPowerSeries σ R` if and only if `r` is a
prime element of `R`. -/
theorem prime_C_iff {R : Type*} [CommRing R] {r : R} :
    Prime (C r : MvPowerSeries σ R) ↔ Prime r := by
  refine ⟨comap_prime C constantCoeff constantCoeff_C, fun hr ↦ ?_⟩
  have : (Ideal.span {r}).IsPrime := (Ideal.span_singleton_prime hr.ne_zero).2 hr
  have hker : RingHom.ker (map (σ := σ) (Ideal.Quotient.mk (Ideal.span {r}))) =
      Ideal.span {C r} := by
    rw [ker_map_of_fg _ (by rw [Ideal.mk_ker]; exact ⟨{r}, by simp⟩), Ideal.mk_ker,
      Ideal.map_span, Set.image_singleton]
  refine (Ideal.span_singleton_prime ((map_ne_zero_iff C C_injective).2 hr.ne_zero)).1 ?_
  exact hker ▸ RingHom.ker_isPrime _

/-- Multiplication by a constant power series `C r` is injective if and only if multiplication by
`r` is. -/
@[simp]
theorem isSMulRegular_C_iff {r : R} :
    IsSMulRegular (MvPowerSeries σ R) (C r : MvPowerSeries σ R) ↔ IsSMulRegular R r := by
  refine ⟨fun h a b hab ↦ C_injective (σ := σ) (h ?_), fun h f g hfg ↦ ext fun n ↦ h ?_⟩
  · simpa only [smul_eq_mul, ← map_mul] using congrArg C hab
  · simpa only [smul_eq_mul, coeff_C_mul] using congrArg (coeff n) hfg

/-- A constant power series `C r` is regular if and only if `r` is. -/
@[simp]
theorem isRegular_C_iff {r : R} : IsRegular (C r : MvPowerSeries σ R) ↔ IsRegular r := by
  rw [isRegular_iff, isRegular_iff, isLeftRegular_iff, isLeftRegular_iff, isSMulRegular_C_iff]
  refine and_congr_right fun _ ↦ ⟨fun h a b hab ↦ C_injective (σ := σ) (h ?_),
    fun h f g hfg ↦ ext fun n ↦ h ?_⟩
  · simpa only [← map_mul] using congrArg C hab
  · simpa only [coeff_mul_C] using congrArg (coeff n) hfg

/-- A natural number `n` is regular in `MvPowerSeries σ R` if and only if it is regular in `R`. -/
theorem isRegular_natCast_iff {n : ℕ} :
    IsRegular (n : MvPowerSeries σ R) ↔ IsRegular (n : R) := by
  rw [← map_natCast C, isRegular_C_iff]

/-- A variable divides a constant power series `C r` only when `r = 0`. -/
@[simp] theorem X_dvd_C_iff {i : σ} {r : R} : (X i : MvPowerSeries σ R) ∣ C r ↔ r = 0 :=
  ⟨fun h ↦ by simpa using X_dvd_iff.1 h 0 (by simp), fun h ↦ by simp [h]⟩

/-- The power series `C r + X i` is a unit if and only if `r` is. -/
@[simp] theorem isUnit_C_add_X_iff {R : Type*} [Ring R] {r : R} {i : σ} :
    IsUnit (C r + X i : MvPowerSeries σ R) ↔ IsUnit r := by
  simp [isUnit_iff_constantCoeff]

end MvPowerSeries
