/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# The coefficients of `(1 - X)⁻ᵈ`

The power series `(1 - X)⁻ᵈ` counts multisets: its coefficient of `Xⁿ` is the number
`d.multichoose n` of multisets of size `n` drawn from `d` elements. This is the shape of the
Hilbert series of a polynomial ring in `d` variables.

## Main results

* `PowerSeries.mk_multichoose_eq_invOneSubPow`: `∑ₙ (d multichoose n) Xⁿ = (1 - X)⁻ᵈ`.
* `PowerSeries.coeff_invOneSubPow_one`: every coefficient of `(1 - X)⁻¹` is one.
* `PowerSeries.invOneSubPow_one_pow`: `((1 - X)⁻¹)ᵈ = (1 - X)⁻ᵈ`.
* `PowerSeries.map_invOneSubPow`, `PowerSeries.map_invOneSubPow_zpow`: mapping coefficients along
  a ring homomorphism preserves `(1 - X)⁻ᵈ` and its integer powers.
* `PowerSeries.coeff_expand_invOneSubPow` gives the coefficients of `(1 - Xᵏ)⁻ᵈ`.
* `PowerSeries.mk_choose_add_sub_mul_one_sub_pow`: `∑ₘ C(m + n - k, n) Xᵐ = Xᵏ (1 - X)⁻⁽ⁿ⁺¹⁾` for
  `k ≤ n`, with the denominator cleared.
-/

public section

namespace PowerSeries

/-- The series `∑ₙ (d multichoose n) Xⁿ` is `(1 - X)⁻ᵈ`, the inverse of `(1 - X)ᵈ`. -/
theorem mk_multichoose_eq_invOneSubPow (R : Type*) [CommRing R] (d : ℕ) :
    mk (fun n ↦ (d.multichoose n : R)) = invOneSubPow R d := by
  cases d with
  | zero =>
    ext n
    cases n <;> simp [invOneSubPow_zero]
  | succ r =>
    rw [invOneSubPow_val_succ_eq_mk_add_choose]
    ext n
    simp only [coeff_mk, Nat.multichoose_eq]
    rw [Nat.succ_add_sub_one, Nat.choose_symm_add]

/-- Every coefficient of the geometric series `(1 - X)⁻¹` is one. -/
@[simp]
theorem coeff_invOneSubPow_one {R : Type*} [CommRing R] (n : ℕ) :
    coeff n (invOneSubPow R 1 : R⟦X⟧) = 1 := by
  simp [invOneSubPow_val_one_eq_invUnitSub_one, coeff_invUnitsSub]

/-- The `d`-th power of the unit `(1 - X)⁻¹` is `(1 - X)⁻ᵈ`. -/
@[simp]
theorem invOneSubPow_one_pow (R : Type*) [CommRing R] (d : ℕ) :
    invOneSubPow R 1 ^ d = invOneSubPow R d := by
  simp_rw [invOneSubPow_eq_inv_one_sub_pow, pow_one]

/-- Mapping coefficients along a ring homomorphism sends `(1 - X)⁻ᵈ` to `(1 - X)⁻ᵈ`. -/
@[simp]
theorem map_invOneSubPow {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (d : ℕ) :
    map f (invOneSubPow R d : R⟦X⟧) = invOneSubPow S d := by
  rw [← mk_multichoose_eq_invOneSubPow, ← mk_multichoose_eq_invOneSubPow]
  ext n
  simp

/-- Mapping coefficients along a ring homomorphism sends each integer power of the unit
`(1 - X)⁻ᵈ` to the same integer power. -/
@[simp]
theorem map_invOneSubPow_zpow {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (d : ℕ)
    (k : ℤ) : map f (↑(invOneSubPow R d ^ k) : R⟦X⟧) = ↑(invOneSubPow S d ^ k) := by
  have h : Units.map (map f : R⟦X⟧ →* S⟦X⟧) (invOneSubPow R d) = invOneSubPow S d :=
    Units.ext (by simp)
  rw [← h, ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass]

/-- The coefficient of `Xᵐ` in `(1 - Xᵏ)⁻ᵈ` is `d multichoose (m / k)` if `k` divides `m`, and `0`
otherwise. -/
theorem coeff_expand_invOneSubPow {R : Type*} [CommRing R] (k : ℕ) (hk : k ≠ 0) (d m : ℕ) :
    coeff m (expand k hk (invOneSubPow R d : R⟦X⟧)) =
      if k ∣ m then (d.multichoose (m / k) : R) else 0 := by
  rw [← mk_multichoose_eq_invOneSubPow, coeff_expand, coeff_mk]

/-- For `k ≤ n`, the series `∑ₘ C(m + n - k, n) Xᵐ` is `Xᵏ (1 - X)⁻⁽ⁿ⁺¹⁾`, here with the
denominator cleared. -/
theorem mk_choose_add_sub_mul_one_sub_pow (R : Type*) [CommRing R] {n k : ℕ} (hk : k ≤ n) :
    mk (fun m ↦ ((m + n - k).choose n : R)) * (1 - X) ^ (n + 1) = X ^ k := by
  have hmk : mk (fun m ↦ ((m + n - k).choose n : R)) =
      X ^ k * mk fun m ↦ ((n + m).choose n : R) := by
    ext m
    rw [coeff_X_pow_mul', coeff_mk]
    split_ifs with hm
    · rw [coeff_mk]
      congr 2
      omega
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  rw [hmk, mul_assoc, mk_add_choose_mul_one_sub_pow_eq_one, mul_one]

end PowerSeries
