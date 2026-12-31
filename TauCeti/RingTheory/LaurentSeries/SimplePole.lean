/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.RingTheory.Polynomial.Cyclotomic.Separable
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Laurent series with at most a simple pole

A Laurent series `f` has at most a simple pole if it is `r X⁻¹ + g` with a power series `g`; the
constant `r` is its residue. This file characterizes these series by their coefficients, and
computes the residue when `f` is the quotient of a power series by one with a simple zero, for
instance by `(ζ + X) ^ a - 1` for an `a`-th root of unity `ζ`, where `a` is a unit.

## Main results

* `TauCeti.LaurentSeries.exists_eq_single_add_ofPowerSeries_iff`: the characterization by
  coefficients.
* `TauCeti.LaurentSeries.exists_eq_single_add_of_X_mul_mul_eq`: division by `X v` for a unit power
  series `v`.
* `TauCeti.LaurentSeries.isUnit_ofPowerSeries_C_add_X_pow_sub_one`,
  `TauCeti.LaurentSeries.exists_eq_single_add_of_C_add_X_pow_sub_one_mul_eq`: if `ζ ^ a = 1` and `a`
  is a unit, then `(ζ + X) ^ a - 1` is a unit of the ring of Laurent series, and division by it.
* `PowerSeries.isUnit_C_add_X_pow_sub_one_of_isRoot_cyclotomic`,
  `TauCeti.LaurentSeries.isUnit_ofPowerSeries_C_add_X_pow_sub_one_of_isRoot_cyclotomic`: if `m` is a
  unit and `ζ` is a root of the cyclotomic polynomial `Φ_m`, then `(ζ + X) ^ a - 1` is a unit power
  series for `m ∤ a`, and a unit of the ring of Laurent series for every unit `a`.
* `PowerSeries.C_add_X_pow_sub_one_dvd_X_of_isRoot_cyclotomic`: under the same hypotheses, if `a` is
  a unit then `(ζ + X) ^ a - 1` divides `X`.
-/

public section

open HahnSeries PowerSeries
open scoped LaurentSeries

namespace TauCeti.LaurentSeries

/-- **Division by a power series with a simple zero.** If `X v f` is a power series `c`, for a unit
power series `v`, then `f` is `r X⁻¹` plus a power series, where `c(0) = v(0) r`. -/
theorem exists_eq_single_add_of_X_mul_mul_eq {R : Type*} [Semiring R] {f : R⸨X⸩} {v c : R⟦X⟧}
    (hv : IsUnit v) (h : ofPowerSeries ℤ R (X * v) * f = ofPowerSeries ℤ R c) {r : R}
    (hr : constantCoeff c = constantCoeff v * r) :
    ∃ g : R⟦X⟧, f = single (-1) r + ofPowerSeries ℤ R g := by
  obtain ⟨v, rfl⟩ := hv
  -- `f` is `X⁻¹` times the power series `p = v⁻¹ c`, whose constant coefficient is `r`.
  set p : R⟦X⟧ := ↑v⁻¹ * c with hp
  have hpr : constantCoeff p = r := by
    rw [hp, map_mul, hr, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  have hX : (↑v⁻¹ : R⟦X⟧) * (X * (v : R⟦X⟧)) = X := by
    rw [← mul_assoc, (commute_X _).eq, mul_assoc, Units.inv_mul, mul_one]
  have hs : (single (-1) 1 : R⸨X⸩) * single 1 1 = 1 := by simp [single_mul_single]
  have hf : f = single (-1) 1 * ofPowerSeries ℤ R p := by
    rw [hp, map_mul, ← h, ← mul_assoc (ofPowerSeries ℤ R _), ← map_mul, hX, ofPowerSeries_X,
      ← mul_assoc, hs, one_mul]
  refine ⟨PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) p, ?_⟩
  nth_rw 1 [hf, eq_X_mul_shift_add_const p]
  rw [map_add, map_mul, ofPowerSeries_X, ofPowerSeries_C, mul_add, ← mul_assoc, hs, one_mul, hpr,
    HahnSeries.C_apply, single_mul_single, add_zero, one_mul, add_comm]

/-- A Laurent series is `r X⁻¹` plus a power series exactly when it has no coefficients below `X⁻¹`
and its residue is `r`. -/
theorem exists_eq_single_add_ofPowerSeries_iff {R : Type*} [Semiring R] {f : R⸨X⸩} {r : R} :
    (∃ g : R⟦X⟧, f = single (-1) r + ofPowerSeries ℤ R g) ↔
      (∀ n < -1, f.coeff n = 0) ∧ f.coeff (-1) = r := by
  refine ⟨?_, fun ⟨hf, hr⟩ ↦ ?_⟩
  · rintro ⟨g, rfl⟩
    refine ⟨fun n hn ↦ ?_, by simp [PowerSeries.coeff_coe]⟩
    rw [coeff_add, coeff_single_of_ne hn.ne, zero_add]
    exact mem_range_ofPowerSeries_iff.1 (Set.mem_range_self g) n (by omega)
  · -- The series `X f` is a power series `p` with constant coefficient `r`.
    obtain ⟨p, hp⟩ : single 1 1 * f ∈ Set.range (ofPowerSeries ℤ R) :=
      mem_range_ofPowerSeries_iff.2 fun n hn ↦ by
        rw [coeff_single_mul, one_mul, hf _ (by omega)]
    refine exists_eq_single_add_of_X_mul_mul_eq (c := p) isUnit_one
      (by rw [mul_one, ofPowerSeries_X, hp]) ?_
    simpa [PowerSeries.coeff_coe, coeff_single_mul, hr] using congrArg (HahnSeries.coeff · 0) hp

/-- If `ζ ^ a = 1` and `a` is a unit, then `(ζ + X) ^ a - 1` is a unit of the ring of Laurent
series. -/
theorem isUnit_ofPowerSeries_C_add_X_pow_sub_one {R : Type*} [CommRing R] {ζ : R} {a : ℕ}
    (ha : IsUnit (a : R)) (hζ : ζ ^ a = 1) :
    IsUnit (ofPowerSeries ℤ R ((PowerSeries.C ζ + X) ^ a - 1)) := by
  obtain ⟨v, hv, -, h⟩ := exists_C_add_X_pow_sub_one_eq_X_mul ha hζ
  rw [h, map_mul, ofPowerSeries_X, ← val_unitX]
  exact (Units.isUnit _).mul (hv.map _)

/-- Let `ζ` be a root of the cyclotomic polynomial `Φ_m`, where `m` is a unit. If `m` does not
divide `a`, then `(ζ + X) ^ a - 1` is a unit power series. -/
theorem _root_.PowerSeries.isUnit_C_add_X_pow_sub_one_of_isRoot_cyclotomic {R : Type*} [CommRing R]
    {ζ : R} {m a : ℕ} (hm : IsUnit (m : R)) (hζ : (Polynomial.cyclotomic m R).IsRoot ζ)
    (ha : ¬m ∣ a) : IsUnit ((PowerSeries.C ζ + X) ^ a - 1) :=
  isUnit_iff_constantCoeff.2 (by
    simpa using Polynomial.isUnit_pow_sub_one_of_isRoot_cyclotomic hm hζ ha)

/-- If `ζ` is a root of the cyclotomic polynomial `Φ_m` and `m` and `a` are units, then
`(ζ + X) ^ a - 1` divides `X` in the ring of power series: it is `X` times a unit if `m ∣ a`, and a
unit otherwise. -/
theorem _root_.PowerSeries.C_add_X_pow_sub_one_dvd_X_of_isRoot_cyclotomic {R : Type*}
    [CommRing R] {ζ : R} {m a : ℕ} (hm : IsUnit (m : R))
    (hζ : (Polynomial.cyclotomic m R).IsRoot ζ) (ha : IsUnit (a : R)) :
    (PowerSeries.C ζ + X) ^ a - 1 ∣ X := by
  by_cases h : m ∣ a
  · obtain ⟨v, hv, -, hX⟩ := exists_C_add_X_pow_sub_one_eq_X_mul ha (orderOf_dvd_iff_pow_eq_one.1
      ((orderOf_dvd_of_pow_eq_one (Polynomial.pow_eq_one_of_isRoot_cyclotomic hζ)).trans h))
    rw [hX]
    exact ⟨↑hv.unit⁻¹, by rw [mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
  · exact (isUnit_C_add_X_pow_sub_one_of_isRoot_cyclotomic hm hζ h).dvd

/-- If `ζ` is a root of the cyclotomic polynomial `Φ_m` and `m` and `a` are units, then
`(ζ + X) ^ a - 1` is a unit of the ring of Laurent series, whether or not `ζ ^ a = 1`. -/
theorem isUnit_ofPowerSeries_C_add_X_pow_sub_one_of_isRoot_cyclotomic {R : Type*} [CommRing R]
    {ζ : R} {m a : ℕ} (hm : IsUnit (m : R)) (hζ : (Polynomial.cyclotomic m R).IsRoot ζ)
    (ha : IsUnit (a : R)) : IsUnit (ofPowerSeries ℤ R ((PowerSeries.C ζ + X) ^ a - 1)) := by
  by_cases h : m ∣ a
  · exact isUnit_ofPowerSeries_C_add_X_pow_sub_one ha (orderOf_dvd_iff_pow_eq_one.1
      ((orderOf_dvd_of_pow_eq_one (Polynomial.pow_eq_one_of_isRoot_cyclotomic hζ)).trans h))
  · exact (isUnit_C_add_X_pow_sub_one_of_isRoot_cyclotomic hm hζ h).map _

/-- **Division by `(ζ + X) ^ a - 1`** for `ζ ^ a = 1` and a unit `a`. If `((ζ + X) ^ a - 1) f` is a
power series `c`, then `f` has at most a simple pole, with residue `ζ c(0) / a`. -/
theorem exists_eq_single_add_of_C_add_X_pow_sub_one_mul_eq {R : Type*} [CommRing R] {ζ : R} {a : ℕ}
    (ha : IsUnit (a : R)) (hζ : ζ ^ a = 1) {f : R⸨X⸩} {c : R⟦X⟧}
    (h : ofPowerSeries ℤ R ((PowerSeries.C ζ + X) ^ a - 1) * f = ofPowerSeries ℤ R c) {r : R}
    (hr : a * r = ζ * constantCoeff c) :
    ∃ g : R⟦X⟧, f = single (-1) r + ofPowerSeries ℤ R g := by
  obtain ⟨v, hv, hvc, hX⟩ := exists_C_add_X_pow_sub_one_eq_X_mul ha hζ
  refine exists_eq_single_add_of_X_mul_mul_eq hv (hX ▸ h) ?_
  have hpow : ζ * ζ ^ (a - 1) = 1 := by
    rcases eq_or_ne a 0 with rfl | ha0
    · have := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 (by simpa using ha))
      exact Subsingleton.elim _ _
    · rw [mul_pow_sub_one ha0, hζ]
  rw [hvc]
  linear_combination -constantCoeff c * hpow - ζ ^ (a - 1) * hr

end TauCeti.LaurentSeries
