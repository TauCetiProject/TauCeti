/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Laurent series with at most a simple pole

A Laurent series `f` has at most a simple pole if it is `r X⁻¹ + g` with a power series `g`; the
constant `r` is its residue. This file characterizes these series by their coefficients, and
computes the residue when `f` is the quotient of a power series by one with a simple zero, for
instance by `(ζ + X) ^ a - 1` for an `a`-th root of unity `ζ`.

## Main results

* `TauCeti.LaurentSeries.exists_eq_single_add_ofPowerSeries_iff`: the characterization by
  coefficients.
* `TauCeti.LaurentSeries.exists_eq_single_add_of_X_mul_mul_eq`: division by `X v` for a unit power
  series `v`.
* `TauCeti.LaurentSeries.isUnit_ofPowerSeries_C_add_X_pow_sub_one`,
  `TauCeti.LaurentSeries.exists_eq_single_add_of_C_add_X_pow_sub_one_mul_eq`: if `ζ ^ a = 1` and `a`
  is a unit, then `(ζ + X) ^ a - 1` is a unit of the ring of Laurent series, and division by it.
-/

public section

open HahnSeries PowerSeries
open scoped LaurentSeries

namespace TauCeti.LaurentSeries

/-- A Laurent series is `r X⁻¹` plus a power series exactly when it has no coefficients below `X⁻¹`
and its residue is `r`. -/
theorem exists_eq_single_add_ofPowerSeries_iff {R : Type*} [Semiring R] {f : R⸨X⸩} {r : R} :
    (∃ g : R⟦X⟧, f = single (-1) r + ofPowerSeries ℤ R g) ↔
      (∀ n < -1, f.coeff n = 0) ∧ f.coeff (-1) = r := by
  refine ⟨?_, fun ⟨hf, hr⟩ ↦ ⟨PowerSeries.mk fun k ↦ f.coeff k, ?_⟩⟩
  · rintro ⟨g, rfl⟩
    refine ⟨fun n hn ↦ ?_, by simp [PowerSeries.coeff_coe]⟩
    simp [PowerSeries.coeff_coe, coeff_single_of_ne hn.ne, show n < 0 by omega]
  · ext n
    rw [coeff_add, PowerSeries.coeff_coe, coeff_single]
    rcases lt_trichotomy n (-1) with hn | rfl | hn
    · simp [hn.ne, show n < 0 by omega, hf n hn]
    · simp [hr]
    · simp [hn.ne', show ¬n < 0 by omega, Int.natAbs_of_nonneg (show 0 ≤ n by omega)]

/-- **Division by a power series with a simple zero.** If `X v f` is a power series `c`, for a unit
power series `v`, then `f` is `r X⁻¹` plus a power series, where `c(0) = v(0) r`. -/
theorem exists_eq_single_add_of_X_mul_mul_eq {R : Type*} [Semiring R] {f : R⸨X⸩} {v c : R⟦X⟧}
    (hv : IsUnit v) (h : ofPowerSeries ℤ R (X * v) * f = ofPowerSeries ℤ R c) {r : R}
    (hr : constantCoeff c = constantCoeff v * r) :
    ∃ g : R⟦X⟧, f = single (-1) r + ofPowerSeries ℤ R g := by
  obtain ⟨v, rfl⟩ := hv
  -- `f` is `X⁻¹` times the power series `v⁻¹ c`, whose constant coefficient is `r`.
  have hc : constantCoeff ((↑v⁻¹ : R⟦X⟧) * c) = r := by
    rw [map_mul, hr, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  have hX : (↑v⁻¹ : R⟦X⟧) * (X * (v : R⟦X⟧)) = X := by
    rw [← mul_assoc, (commute_X _).eq, mul_assoc, Units.inv_mul, mul_one]
  have hs : (single (-1) 1 : R⸨X⸩) * single 1 1 = 1 := by simp [single_mul_single]
  have hf : f = single (-1) 1 * ofPowerSeries ℤ R ((↑v⁻¹ : R⟦X⟧) * c) := by
    rw [map_mul, ← h, ← mul_assoc (ofPowerSeries ℤ R _), ← map_mul, hX, ofPowerSeries_X,
      ← mul_assoc, hs, one_mul]
  refine ⟨PowerSeries.mk fun n ↦ coeff (n + 1) ((↑v⁻¹ : R⟦X⟧) * c), ?_⟩
  rw [hf, eq_X_mul_shift_add_const ((↑v⁻¹ : R⟦X⟧) * c), hc, map_add, mul_add, map_mul,
    ofPowerSeries_X, ← mul_assoc, hs, one_mul, ofPowerSeries_C, HahnSeries.C_apply,
    single_mul_single, one_mul, add_zero, add_comm]
  simp

/-- If `ζ ^ a = 1` and `a` is a unit, then `(ζ + X) ^ a - 1` is `X` times a unit power series with
constant coefficient `a ζ ^ (a - 1)`. -/
private theorem exists_C_add_X_pow_sub_one_eq {R : Type*} [CommRing R] {ζ : R} {a : ℕ}
    (ha : IsUnit (a : R)) (hζ : ζ ^ a = 1) : ∃ v : R⟦X⟧,
      IsUnit v ∧ constantCoeff v = a * ζ ^ (a - 1) ∧ (PowerSeries.C ζ + X) ^ a - 1 = X * v := by
  obtain ⟨v, hv⟩ : X ∣ (PowerSeries.C ζ + X) ^ a - 1 := X_dvd_iff.2 (by simp [hζ])
  have hvc : constantCoeff v = a * ζ ^ (a - 1) := by
    -- Both sides are the constant coefficient of the derivative of `(ζ + X) ^ a - 1`.
    simpa [eq_comm] using congrArg (fun f ↦ constantCoeff (d⁄dX f)) hv
  refine ⟨v, isUnit_iff_constantCoeff.2 ?_, hvc, hv⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · simpa [hvc] using ha
  · exact hvc ▸ ha.mul ((IsUnit.of_pow_eq_one hζ ha0).pow _)

/-- If `ζ ^ a = 1` and `a` is a unit, then `(ζ + X) ^ a - 1` is a unit of the ring of Laurent
series. -/
theorem isUnit_ofPowerSeries_C_add_X_pow_sub_one {R : Type*} [CommRing R] {ζ : R} {a : ℕ}
    (ha : IsUnit (a : R)) (hζ : ζ ^ a = 1) :
    IsUnit (ofPowerSeries ℤ R ((PowerSeries.C ζ + X) ^ a - 1)) := by
  obtain ⟨v, hv, -, h⟩ := exists_C_add_X_pow_sub_one_eq ha hζ
  rw [h, map_mul, ofPowerSeries_X, ← val_unitX]
  exact (Units.isUnit _).mul (hv.map _)

/-- **Division by `(ζ + X) ^ a - 1`** for `ζ ^ a = 1` and a unit `a`. If `((ζ + X) ^ a - 1) f` is a
power series `c`, then `f` has at most a simple pole, with residue `ζ c(0) / a`. -/
theorem exists_eq_single_add_of_C_add_X_pow_sub_one_mul_eq {R : Type*} [CommRing R] {ζ : R} {a : ℕ}
    (ha : IsUnit (a : R)) (hζ : ζ ^ a = 1) {f : R⸨X⸩} {c : R⟦X⟧}
    (h : ofPowerSeries ℤ R ((PowerSeries.C ζ + X) ^ a - 1) * f = ofPowerSeries ℤ R c) {r : R}
    (hr : a * r = ζ * constantCoeff c) :
    ∃ g : R⟦X⟧, f = single (-1) r + ofPowerSeries ℤ R g := by
  obtain ⟨v, hv, hvc, hX⟩ := exists_C_add_X_pow_sub_one_eq ha hζ
  refine exists_eq_single_add_of_X_mul_mul_eq hv (hX ▸ h) ?_
  have hpow : ζ * ζ ^ (a - 1) = 1 := by
    rcases eq_or_ne a 0 with rfl | ha0
    · have := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 (by simpa using ha))
      exact Subsingleton.elim _ _
    · rw [mul_pow_sub_one ha0, hζ]
  rw [hvc]
  linear_combination -constantCoeff c * hpow - ζ ^ (a - 1) * hr

end TauCeti.LaurentSeries
