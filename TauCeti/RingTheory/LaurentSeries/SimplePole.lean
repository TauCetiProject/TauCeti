/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Data.Nat.Choose.Basic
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
* `TauCeti.LaurentSeries.constantCoeff_eq_and_coeff_one_eq_of_X_mul_mul_eq`,
  `TauCeti.LaurentSeries.two_mul_natCast_mul_constantCoeff_eq`: the constant term that follows the
  simple pole in these quotients.
* `TauCeti.LaurentSeries.exists_eq_single_add_and_constantCoeff_eq`,
  `TauCeti.LaurentSeries.exists_eq_ofPowerSeries_of_isRoot_cyclotomic`: the residue and the constant
  term after division by `(ζ + X) ^ a - 1`, over a `ℚ`-algebra if `ζ ^ a = 1` and `a ≠ 0`; and, if
  `m` is a unit, for a root `ζ` of `Φ_m` with `m ∤ a`, where there is no pole.
* `TauCeti.LaurentSeries.exists_ringInverse_rescale_log_eq`: the inverse of `log (1 + X / ζ)` is
  `ζ / X + 1 / 2 + O(X)`.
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

/-- **The first two terms after multiplication by a power series with a simple zero.** If
`X v (r X⁻¹ + g)` is the power series `c`, then `c(0) = v(0) r` and the linear coefficient of `c` is
`v₁ r + v(0) g(0)`, where `v₁` is the linear coefficient of `v`. -/
theorem constantCoeff_eq_and_coeff_one_eq_of_X_mul_mul_eq {R : Type*} [Semiring R]
    {v g c : R⟦X⟧} {r : R}
    (h : ofPowerSeries ℤ R (X * v) * (single (-1) r + ofPowerSeries ℤ R g) = ofPowerSeries ℤ R c) :
    constantCoeff c = constantCoeff v * r ∧
      PowerSeries.coeff 1 c = PowerSeries.coeff 1 v * r + constantCoeff v * constantCoeff g := by
  have hc : c = v * PowerSeries.C r + X * (v * g) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    have hX : ofPowerSeries ℤ R X * single (-1) r = ofPowerSeries ℤ R (PowerSeries.C r) := by
      rw [ofPowerSeries_X, ofPowerSeries_C, single_mul_single, one_mul, add_neg_cancel,
        HahnSeries.C_apply]
    rw [← h, ← mul_assoc X v g, ← (commute_X v).eq, map_mul _ v X, mul_add, mul_assoc, hX]
    simp only [map_add, map_mul]
  rw [hc]
  constructor
  · simp
  · rw [map_add, PowerSeries.coeff_mul_C, ← zero_add 1, coeff_succ_X_mul]
    simp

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

/-- **The constant term after division by `(ζ + X) ^ a - 1`** for `ζ ^ a = 1`. If
`((ζ + X) ^ a - 1) (r X⁻¹ + g)` is a power series `c` with linear coefficient `c₁`, then
`a g(0) = ζ c₁ - (a - 1) c(0) / 2`, written here without denominators. -/
theorem two_mul_natCast_mul_constantCoeff_eq {R : Type*} [CommRing R] {ζ : R} {a : ℕ}
    (hζ : ζ ^ a = 1) {r : R} {g c : R⟦X⟧}
    (h : ofPowerSeries ℤ R ((PowerSeries.C ζ + X) ^ a - 1) *
      (single (-1) r + ofPowerSeries ℤ R g) = ofPowerSeries ℤ R c) :
    2 * (a * constantCoeff g) =
      2 * (ζ * PowerSeries.coeff 1 c) - (a - 1) * constantCoeff c := by
  have hco (k : ℕ) : PowerSeries.coeff k ((PowerSeries.C ζ + X) ^ a) =
      ζ ^ (a - k) * (a.choose k : R) := by
    have h := Polynomial.coeff_X_add_C_pow ζ a k
    rw [← Polynomial.coeff_coe] at h
    simpa [add_comm] using h
  obtain ⟨v, hv⟩ : X ∣ (PowerSeries.C ζ + X) ^ a - 1 := X_dvd_iff.2 (by simp [hζ])
  have hv0 : constantCoeff v = ζ ^ (a - 1) * a := by
    have := congrArg (PowerSeries.coeff 1) hv
    rw [map_sub, hco, ← zero_add 1, coeff_succ_X_mul] at this
    simpa [PowerSeries.coeff_one] using this.symm
  have hv1 : PowerSeries.coeff 1 v = ζ ^ (a - 2) * (a.choose 2 : R) := by
    have := congrArg (PowerSeries.coeff 2) hv
    rw [map_sub, hco, ← one_add_one_eq_two, coeff_succ_X_mul] at this
    simpa [PowerSeries.coeff_one] using this.symm
  rw [hv] at h
  obtain ⟨h0, h1⟩ := constantCoeff_eq_and_coeff_one_eq_of_X_mul_mul_eq h
  rw [h0, h1, hv0, hv1]
  have hch : (a.choose 2 : R) * 2 = a * (a - 1) := by
    have h := congrArg (Nat.cast (R := R)) (Nat.sq_eq_add_two_mul_choose_two a)
    push_cast at h
    linear_combination -h
  rcases a with _ | _ | a
  · simp
  · rw [zero_add, pow_one] at hζ
    simp [hζ]
  · simp only [show a + 1 + 1 - 2 = a by omega, show a + 1 + 1 - 1 = a + 1 by omega]
    linear_combination (-2 * ((a + 1 + 1 : ℕ) : R) * constantCoeff g) * hζ - ζ ^ (a + 1) * r * hch

/-- **Division by `(ζ + X) ^ a - 1`** for `ζ ^ a = 1` and `a ≠ 0` over a `ℚ`-algebra, with the
constant term. If `((ζ + X) ^ a - 1) f` is a power series `c` with linear coefficient `c₁`, then `f`
is `ζ c(0) / a X⁻¹ + g` with a power series `g`, where `g(0) = ζ c₁ / a - (a - 1) c(0) / (2 a)`. -/
theorem exists_eq_single_add_and_constantCoeff_eq {K : Type*} [CommRing K] [Algebra ℚ K] {ζ : K}
    {a : ℕ} (ha : a ≠ 0) (hζ : ζ ^ a = 1) {f : K⸨X⸩} {c : K⟦X⟧}
    (h : ofPowerSeries ℤ K ((PowerSeries.C ζ + X) ^ a - 1) * f = ofPowerSeries ℤ K c) :
    ∃ g : K⟦X⟧, f = single (-1) ((a : ℚ)⁻¹ • (ζ * constantCoeff c)) + ofPowerSeries ℤ K g ∧
      constantCoeff g = (a : ℚ)⁻¹ • (ζ * PowerSeries.coeff 1 c) -
        ((a - 1) / (2 * a) : ℚ) • constantCoeff c := by
  have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 ha
  have hn (x : K) : (a : K) * x = (a : ℚ) • x := by rw [Algebra.smul_def, map_natCast]
  obtain ⟨g, rfl⟩ := exists_eq_single_add_of_C_add_X_pow_sub_one_mul_eq
    (isUnit_natCast_of_ne_zero ℚ ha) hζ h (r := (a : ℚ)⁻¹ • (ζ * constantCoeff c))
    (by rw [hn, smul_inv_smul₀ ha'])
  refine ⟨g, rfl, ?_⟩
  have h2 := two_mul_natCast_mul_constantCoeff_eq hζ h
  have h3 : (2 * a : ℚ) • constantCoeff g =
      (2 : ℚ) • (ζ * PowerSeries.coeff 1 c) - (a - 1 : ℚ) • constantCoeff c := by
    simpa [Algebra.smul_def, mul_assoc, map_ofNat (algebraMap ℚ K) 2] using h2
  rw [← inv_smul_smul₀ (mul_ne_zero two_ne_zero ha') (constantCoeff g), h3, smul_sub, smul_smul,
    smul_smul]
  congr 2 <;> field_simp

/-- **Division by `(ζ + X) ^ a - 1`** for a root `ζ` of the cyclotomic polynomial `Φ_m`, where `m`
is a unit and does not divide `a`. If `((ζ + X) ^ a - 1) f` is a power series `c`, then `f` is a
power series with constant term `c(0) / (ζ ^ a - 1)`. -/
theorem exists_eq_ofPowerSeries_of_isRoot_cyclotomic {R : Type*} [CommRing R] {ζ : R} {m a : ℕ}
    (hm : IsUnit (m : R)) (hζ : (Polynomial.cyclotomic m R).IsRoot ζ) (ha : ¬m ∣ a) {f : R⸨X⸩}
    {c : R⟦X⟧}
    (h : ofPowerSeries ℤ R ((PowerSeries.C ζ + X) ^ a - 1) * f = ofPowerSeries ℤ R c) :
    ∃ g : R⟦X⟧, f = ofPowerSeries ℤ R g ∧
      constantCoeff g = Ring.inverse (ζ ^ a - 1) * constantCoeff c := by
  have hu := isUnit_C_add_X_pow_sub_one_of_isRoot_cyclotomic hm hζ ha
  refine ⟨Ring.inverse ((PowerSeries.C ζ + X) ^ a - 1) * c, ?_, ?_⟩
  · rw [map_mul, ← h, ← mul_assoc, ← map_mul, Ring.inverse_mul_cancel _ hu, map_one, one_mul]
  · rw [map_mul, hu.map_ringInverse]
    simp

/-- The inverse of the series `log (1 + X / ζ)` is `ζ / X + 1 / 2 + O(X)`. -/
theorem exists_ringInverse_rescale_log_eq {K : Type*} [CommRing K] [Algebra ℚ K] (ζ : Kˣ) :
    ∃ e : K⟦X⟧, Ring.inverse (ofPowerSeries ℤ K
        (PowerSeries.rescale ((ζ⁻¹ : Kˣ) : K) (PowerSeries.log K))) =
      single (-1) (ζ : K) + ofPowerSeries ℤ K e ∧
      PowerSeries.constantCoeff e = algebraMap ℚ K (1 / 2) := by
  set h := PowerSeries.rescale ((ζ⁻¹ : Kˣ) : K) (PowerSeries.log K)
  set v : K⟦X⟧ := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) h
  have hv0 : PowerSeries.constantCoeff v = ((ζ⁻¹ : Kˣ) : K) := by
    simp [v, h, PowerSeries.coeff_rescale, PowerSeries.coeff_log,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hv1 : PowerSeries.coeff 1 v = -(((ζ⁻¹ : Kˣ) : K) ^ 2 * algebraMap ℚ K (1 / 2)) := by
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_log,
      ite_eq_right (by decide), ← mul_neg, ← map_neg]
    norm_num
  have hX : h = PowerSeries.X * v := by
    have h0 : PowerSeries.constantCoeff h = 0 := by
      simp [h, PowerSeries.coeff_rescale, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [← PowerSeries.sub_const_eq_X_mul_shift, h0, map_zero, sub_zero]
  have hv : IsUnit v := PowerSeries.isUnit_iff_constantCoeff.2 (by simp [hv0])
  have hh : IsUnit (ofPowerSeries ℤ K h) := by
    rw [hX, map_mul, HahnSeries.ofPowerSeries_X, ← LaurentSeries.val_unitX]
    exact (Units.isUnit _).mul (hv.map _)
  have hinv : ofPowerSeries ℤ K (PowerSeries.X * v) * Ring.inverse (ofPowerSeries ℤ K h) =
      ofPowerSeries ℤ K 1 := by
    rw [← hX, Ring.mul_inverse_cancel _ hh, map_one]
  obtain ⟨e, he⟩ := exists_eq_single_add_of_X_mul_mul_eq hv hinv (r := (ζ : K))
    (by simp [hv0])
  refine ⟨e, he, ?_⟩
  rw [he] at hinv
  have h1 := (constantCoeff_eq_and_coeff_one_eq_of_X_mul_mul_eq hinv).2
  rw [hv0, hv1, PowerSeries.coeff_one, ite_eq_right one_ne_zero] at h1
  have h2 : (ζ : K) * ((ζ⁻¹ : Kˣ) : K) = 1 := ζ.mul_inv
  linear_combination -(ζ : K) * h1 + (algebraMap ℚ K (1 / 2) * (ζ * ((ζ⁻¹ : Kˣ) : K) + 1) -
    PowerSeries.constantCoeff e) * h2

end TauCeti.LaurentSeries
