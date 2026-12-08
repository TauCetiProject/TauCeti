/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.FractionalIdeal.Inverse
-- Non-public: fractional ideals as additive subgroups, and multiplication by elements of `1`.
import TauCeti.RingTheory.FractionalIdeal.Basic

/-!
# Inversion of fractional ideals

`FractionalIdeal.mul_inv_of_isUnit` states that `(J * I)⁻¹ = J⁻¹ * I⁻¹`
for invertible `J` and arbitrary `I`. This describes how inversion changes
when a fractional ideal is rescaled by an invertible factor.

Mathlib's `FractionalIdeal.mul_one_div_le_one` says `I (1 / I) ≤ 1` for every fractional ideal `I`
of a domain. This file also records its elementwise form: the product of an element of `I⁻¹` and
an element of `I` is integral (`FractionalIdeal.mul_mem_one_of_mem_inv`). No invertibility of `I`
is needed. Consequently a `2 × 2` matrix `(a b; c d)` with `a, d ∈ R`, `b ∈ I⁻¹` and `c ∈ I` has
integral determinant `ad - bc` (`Matrix.det_fin_two_mem_one_of_mem_inv`).

Finally, a nonzero fractional ideal `I` contains a nonzero element `s` of `R` with `s ∈ I⁻¹`, so
that `s I ⊆ R` (`FractionalIdeal.exists_ne_zero_algebraMap_mem_and_mem_inv`).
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

/-- The product of an element of `I⁻¹` and an element of `I` lies in the unit fractional ideal
`1`. -/
theorem mul_mem_one_of_mem_inv {I : FractionalIdeal R⁰ K} {x y : K} (hx : x ∈ I⁻¹) (hy : y ∈ I) :
    x * y ∈ (1 : FractionalIdeal R⁰ K) := by
  have h : I⁻¹ * I ≤ 1 := by
    rw [mul_comm, inv_eq]
    exact mul_one_div_le_one
  exact h (mul_mem_mul hx hy)

/-- A nonzero fractional ideal `I` contains a nonzero element `s` of `R` that also lies in `I⁻¹`,
that is, with `s I ⊆ R`. -/
theorem exists_ne_zero_algebraMap_mem_and_mem_inv {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) :
    ∃ s : R, s ≠ 0 ∧ algebraMap R K s ∈ I ∧ algebraMap R K s ∈ I⁻¹ := by
  obtain ⟨a, ha0, ha⟩ := exists_ne_zero_mem_isInteger hI
  obtain ⟨d, hd, hdint⟩ := I.isFractional
  refine ⟨d * a, mul_ne_zero (nonZeroDivisors.ne_zero hd) ha0, ?_, (mem_inv_iff hI).mpr ?_⟩
  · rw [map_mul]
    exact mul_mem_of_mem_one_left (coe_mem_one _ _) ha
  · intro y hy
    obtain ⟨b, hb⟩ := hdint y hy
    rw [map_mul, mul_right_comm, ← Algebra.smul_def, ← hb, ← map_mul]
    exact coe_mem_one _ _

end FractionalIdeal

namespace Matrix

open FractionalIdeal

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- A `2 × 2` matrix `(a b; c d)` with `a, d ∈ R`, `b ∈ I⁻¹` and `c ∈ I` has integral
determinant `ad - bc`, for any fractional ideal `I`. -/
theorem det_fin_two_mem_one_of_mem_inv (M : Matrix (Fin 2) (Fin 2) K)
    {I : FractionalIdeal R⁰ K} (h00 : M 0 0 ∈ (1 : FractionalIdeal R⁰ K))
    (h11 : M 1 1 ∈ (1 : FractionalIdeal R⁰ K)) (h01 : M 0 1 ∈ I⁻¹) (h10 : M 1 0 ∈ I) :
    M.det ∈ (1 : FractionalIdeal R⁰ K) := by
  rw [det_fin_two]
  exact sub_mem (mul_mem_of_mem_one_left h00 h11) (mul_mem_one_of_mem_inv h01 h10)

end Matrix
