/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FractionalIdeal.Inverse

/-!
# Inversion of fractional ideals

`FractionalIdeal.mul_inv_of_isUnit` states that `(J * I)⁻¹ = J⁻¹ * I⁻¹`
for invertible `J` and arbitrary `I`. This describes how inversion changes
when a fractional ideal is rescaled by an invertible factor.
-/

public section

open scoped nonZeroDivisors

namespace FractionalIdeal

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- Multiplication by an invertible fractional ideal `J` transforms the inverse of `I` by
multiplication by `J⁻¹`, even when `I` is not invertible. -/
theorem mul_inv_of_isUnit (I : FractionalIdeal R⁰ K) {J : FractionalIdeal R⁰ K}
    (hJ : IsUnit J) : (J * I)⁻¹ = J⁻¹ * I⁻¹ := by
  have hcancel : J * J⁻¹ = 1 := (mul_inv_cancel_iff_isUnit K).mpr hJ
  have hrecover (L : FractionalIdeal R⁰ K) : J⁻¹ * (J * L) = L := by
    rw [← mul_assoc, mul_comm J⁻¹ J, hcancel, one_mul]
  by_cases hI : I = 0
  · rw [hI, mul_zero, inv_zero', mul_zero]
  have hJI : J * I ≠ 0 := by
    intro h
    apply hI
    rw [← hrecover I, h, mul_zero]
  apply le_antisymm
  · have hle : J * (J * I)⁻¹ ≤ I⁻¹ := by
      rw [inv_eq (I := I), le_div_iff_mul_le hI, mul_right_comm, inv_eq (I := J * I)]
      exact mul_one_div_le_one
    calc
      (J * I)⁻¹ = J⁻¹ * (J * (J * I)⁻¹) := (hrecover _).symm
      _ ≤ J⁻¹ * I⁻¹ := by gcongr
  · rw [inv_eq (I := J * I), le_div_iff_mul_le hJI]
    calc
      (J⁻¹ * I⁻¹) * (J * I) = (J * J⁻¹) * (I * I⁻¹) := by ac_rfl
      _ = I * I⁻¹ := by rw [hcancel, one_mul]
      _ ≤ 1 := mul_one_div_le_one

end FractionalIdeal
