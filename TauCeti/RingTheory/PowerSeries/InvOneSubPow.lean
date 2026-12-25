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
* `PowerSeries.coeff_expand_invOneSubPow`, `PowerSeries.expand_invOneSubPow_eq_mk`: the series
  `(1 - Xᵏ)⁻ᵈ` is `∑ⱼ (d multichoose j) Xᵏʲ`.
* `PowerSeries.map_mk_ite_dvd_multichoose`: ring homomorphisms preserve `∑ⱼ (d multichoose j) Xᵏʲ`,
  over any semiring.
* `PowerSeries.natCast_coeff_prod_mk_multichoose`: coefficients of finite products of these
  series are casts of the corresponding natural numbers.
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

/-- The series `(1 - Xᵏ)⁻ᵈ` is `∑ⱼ (d multichoose j) Xᵏʲ`. -/
theorem expand_invOneSubPow_eq_mk (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0) (d : ℕ) :
    expand k hk (invOneSubPow R d : R⟦X⟧) =
      mk fun m ↦ if k ∣ m then (d.multichoose (m / k) : R) else 0 := by
  ext m
  rw [coeff_expand_invOneSubPow, coeff_mk]

/-- Mapping coefficients along a ring homomorphism preserves `∑ⱼ (d multichoose j) Xᵏʲ`. Over a
commutative ring this series is `(1 - Xᵏ)⁻ᵈ`, by `PowerSeries.expand_invOneSubPow_eq_mk`. -/
theorem map_mk_ite_dvd_multichoose {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (k d : ℕ) : map f (mk fun m ↦ if k ∣ m then (d.multichoose (m / k) : R) else 0) =
      mk fun m ↦ if k ∣ m then (d.multichoose (m / k) : S) else 0 := by
  ext m
  simp [apply_ite f]

/-- For positive steps `k i`, the coefficients of
`∏_{i ∈ s} ∑_j multichoose(c i, j) x^((k i) j)` over a commutative
semiring are the casts of those over `ℕ`. The divisibility formula below also allows zero
steps, for which the corresponding factor is the constant series `1`. -/
theorem natCast_coeff_prod_mk_multichoose (R : Type*) [CommSemiring R] {ι : Type*}
    (s : Finset ι) (k c : ι → ℕ) (d : ℕ) :
    ((coeff d (∏ i ∈ s, PowerSeries.mk fun m =>
        if k i ∣ m then Nat.multichoose (c i) (m / k i) else 0) : ℕ) : R) =
      coeff d (∏ i ∈ s, PowerSeries.mk fun m =>
        if k i ∣ m then (Nat.multichoose (c i) (m / k i) : R) else 0) := by
  simp only [← map_mk_ite_dvd_multichoose (Nat.castRingHom R), ← map_prod, coeff_map,
    eq_natCast, Nat.cast_id]

end PowerSeries
