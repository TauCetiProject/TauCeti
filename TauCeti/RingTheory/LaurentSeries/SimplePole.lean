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
instance by `(ζ + X) ^ a - 1` for a root of unity `ζ`.

## Main results

* `TauCeti.LaurentSeries.exists_eq_single_add_ofPowerSeries_iff`: the characterization by
  coefficients.
* `TauCeti.LaurentSeries.exists_eq_single_add_of_X_mul_mul_eq`: division by `X v` for a unit power
  series `v`.
* `TauCeti.LaurentSeries.exists_eq_single_add_of_C_add_X_pow_sub_one_mul_eq`: division by
  `(ζ + X) ^ a - 1`.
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

/-- **Division by `(ζ + X) ^ a - 1`**, for a constant `ζ` of a field in which `a` is not zero. If
`((ζ + X) ^ a - 1) f` is a power series `c`, then `f` has a pole only if `ζ ^ a = 1`. The pole is
simple, with residue `ζ c(0) / a`. -/
theorem exists_eq_single_add_of_C_add_X_pow_sub_one_mul_eq {K : Type*} [Field K] {ζ : K} {a : ℕ}
    (ha : (a : K) ≠ 0) [Decidable (ζ ^ a = 1)] {f : K⸨X⸩} {c : K⟦X⟧}
    (h : ofPowerSeries ℤ K ((PowerSeries.C ζ + X) ^ a - 1) * f = ofPowerSeries ℤ K c) :
    ∃ g : K⟦X⟧, f = single (-1) (if ζ ^ a = 1 then ζ * constantCoeff c / a else 0) +
      ofPowerSeries ℤ K g := by
  set w := (PowerSeries.C ζ + X : K⟦X⟧) ^ a - 1 with hw
  have hwc : constantCoeff w = ζ ^ a - 1 := by simp [hw]
  split_ifs with hζ
  · -- The factor `w` is `X` times a series with constant term `a ζ ^ (a - 1)`.
    obtain ⟨v, hv⟩ := X_dvd_iff.2 (hwc.trans (by rw [hζ, sub_self]))
    have hvc : constantCoeff v = a * ζ ^ (a - 1) := by
      -- Both sides are the constant coefficient of the derivative of `w`.
      have h₁ : constantCoeff (d⁄dX (X * v)) = constantCoeff v := by simp
      have h₂ : constantCoeff (d⁄dX w) = a * ζ ^ (a - 1) := by simp [hw]
      rw [← h₁, ← hv, h₂]
    have hpow : ζ * ζ ^ (a - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero (by rintro rfl; simp at ha)), hζ]
    refine exists_eq_single_add_of_X_mul_mul_eq ?_ (hv ▸ h) ?_
    · rw [isUnit_iff_constantCoeff, hvc]
      exact (mul_ne_zero ha (right_ne_zero_of_mul_eq_one hpow)).isUnit
    · rw [hvc]
      field_simp
      linear_combination -constantCoeff c * hpow
  · -- The factor `w` is a unit.
    have hw0 : constantCoeff w ≠ 0 := by rwa [hwc, sub_ne_zero]
    refine ⟨w⁻¹ * c, ?_⟩
    rw [single_eq_zero, zero_add, map_mul, ← h, ← mul_assoc, ← map_mul,
      PowerSeries.inv_mul_cancel _ hw0, map_one, one_mul]
end TauCeti.LaurentSeries
