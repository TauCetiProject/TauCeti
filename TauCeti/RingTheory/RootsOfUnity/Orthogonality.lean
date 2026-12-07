/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Orthogonality of the characters of `ℤ ⧸ m`

For a primitive `m`-th root of unity `ζ`, the maps `a ↦ (ζ ^ e) ^ a` are the characters of
`ℤ ⧸ m`. This file records their orthogonality: summing `(ζ ^ e) ^ a` over `a < m` gives `m` when
`m ∣ e` and `0` otherwise, for natural and for integral exponents `e`, and the analogous
statements for products over several variables.

## Main results

* `IsPrimitiveRoot.sum_pow_pow_eq`: in a commutative semiring with cancellation of nonzero
  factors, `∑ a : Fin m, (ζ ^ e) ^ a` is `m` if `m ∣ e`, and zero otherwise;
  `IsPrimitiveRoot.sum_range_pow_pow_eq` is the same sum over `Finset.range m`.
* `IsPrimitiveRoot.sum_units_zpow_pow_eq`: the integral-exponent version for a unit in the same
  semiring.
* `IsPrimitiveRoot.sum_map_units_zpow_mul_eq`: integral-exponent orthogonality after mapping the
  unit to another semiring.
* `IsPrimitiveRoot.sum_zpow_pow_eq`: the same for an integral exponent `e`, in a semifield.
* `IsPrimitiveRoot.sum_prod_pow_pow_eq`: the version in several variables, summing
  `∏ᵢ (ζ ^ eᵢ) ^ jᵢ` over `j : ι → Fin m`.
* `IsPrimitiveRoot.sum_prod_pow_mul_inv_pow_eq`: in a semifield, for multi-indices `α, β` with
  entries below `m`, summing `∏ᵢ (ζ ^ βᵢ * ζ⁻¹ ^ αᵢ) ^ jᵢ` over `j : ι → Fin m` gives `m ^ card ι`
  when `β = α` and zero otherwise.
-/

public section

namespace IsPrimitiveRoot

variable {R : Type*} [CommSemiring R] [IsCancelMulZero R]

/-- **Orthogonality of characters.** In a commutative semiring in which nonzero factors cancel,
the sum of the powers `(ζ ^ e) ^ a` over `a < m` of a primitive `m`-th root of unity `ζ` is `m` if
`m` divides `e`, and zero otherwise. -/
theorem sum_pow_pow_eq {ζ : R} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (e : ℕ) :
    ∑ a : Fin m, (ζ ^ e) ^ (a : ℕ) = if m ∣ e then (m : R) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun a ↦ (ζ ^ e) ^ a)]
  split_ifs with h
  · simp [(hζ.pow_eq_one_iff_dvd e).mpr h]
  · have hw : ζ ^ e ≠ 1 := fun h' ↦ h ((hζ.pow_eq_one_iff_dvd e).mp h')
    obtain _ | k := m
    · simp
    -- Multiplying by `ζ ^ e` permutes the terms cyclically, so it fixes the sum.
    have hw1 : (ζ ^ e) ^ (k + 1) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    by_contra hs
    refine hw (mul_right_cancel₀ hs ?_)
    rw [one_mul, Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ', ← pow_succ', hw1,
      pow_zero]
    simp only [← pow_succ']

/-- **Orthogonality of characters** over `Finset.range`: the sum of the powers `(ζ ^ e) ^ a` over
`a < m` of a primitive `m`-th root of unity `ζ` is `m` if `m` divides `e`, and zero otherwise. -/
theorem sum_range_pow_pow_eq {ζ : R} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (e : ℕ) :
    ∑ a ∈ Finset.range m, (ζ ^ e) ^ a = if m ∣ e then (m : R) else 0 := by
  rw [← hζ.sum_pow_pow_eq e, Fin.sum_univ_eq_sum_range (fun a ↦ (ζ ^ e) ^ a)]

/-- For a unit whose image is a primitive `m`-th root of unity, the sum of the powers of its
integer power `e` over the first `m` exponents is `m` if `m` divides `e` and zero otherwise. -/
theorem sum_units_zpow_pow_eq {ζ : Rˣ} {m : ℕ} (hζ : IsPrimitiveRoot (ζ : R) m) (e : ℤ) :
    ∑ a : Fin m, (↑(ζ ^ e) : R) ^ (a : ℕ) = if (m : ℤ) ∣ e then (m : R) else 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have : NeZero m := ⟨hm.ne'⟩
  rw [zpow_eq_zpow_emod' e (coe_units_iff.mp hζ).pow_eq_one, ← ZMod.val_intCast, zpow_natCast,
    Units.val_pow_eq_pow_val, hζ.sum_pow_pow_eq]
  simp only [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- The signed character sum of the image of a primitive root under a semiring homomorphism
is the modulus if the exponent is zero modulo it, and zero otherwise. -/
theorem sum_map_units_zpow_mul_eq {S : Type*} [Semiring S] {ζ : Rˣ} {m : ℕ}
    (hζ : IsPrimitiveRoot (ζ : R) m) (f : R →+* S) (e : ℤ) :
    (∑ j ∈ Finset.range m, (↑((Units.map f.toMonoidHom ζ) ^ (e * (j : ℤ))) : S)) =
      if (e : ZMod m) = 0 then (m : S) else 0 := by
  have hc (k : ℤ) : f (↑(ζ ^ k) : R) = (↑((Units.map f.toMonoidHom ζ) ^ k) : S) := by
    rw [← map_zpow]
    exact (Units.coe_map f.toMonoidHom _).symm
  have h := hζ.sum_units_zpow_pow_eq e
  rw [Fin.sum_univ_eq_sum_range] at h
  simp_rw [← Units.val_pow_eq_pow_val, ← zpow_natCast (ζ ^ e), ← zpow_mul,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  simpa only [map_sum, hc, apply_ite, map_natCast, map_zero] using congrArg f h

/-- **Orthogonality of characters, for an integral exponent.** In a semifield, the sum of the
powers `(ζ ^ e) ^ a` over `a < m` of a primitive `m`-th root of unity `ζ` is `m` if `m` divides the
integer `e`, and zero otherwise. -/
theorem sum_zpow_pow_eq {K : Type*} [Semifield K] {ζ : K} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (e : ℤ) :
    ∑ a : Fin m, (ζ ^ e) ^ (a : ℕ) = if (m : ℤ) ∣ e then (m : K) else 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hu : IsPrimitiveRoot (↑(Units.mk0 ζ (hζ.ne_zero hm.ne')) : K) m := by
    simpa only [Units.val_mk0] using hζ
  simpa only [Units.val_zpow_eq_zpow_val, Units.val_mk0] using hu.sum_units_zpow_pow_eq e

/-- **Orthogonality of characters in several variables.** In a commutative semiring in which
nonzero factors cancel, the sum of `∏ᵢ (ζ ^ eᵢ) ^ jᵢ` over `j ∈ {0, …, m - 1} ^ ι`, for a primitive
`m`-th root of unity `ζ`, is the product over `i` of `m` if `m` divides `eᵢ`, and zero otherwise. -/
theorem sum_prod_pow_pow_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {ζ : R} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (e : ι → ℕ) :
    ∑ j : ι → Fin m, ∏ i, (ζ ^ e i) ^ (j i : ℕ) = ∏ i, if m ∣ e i then (m : R) else 0 := by
  simp only [← hζ.sum_pow_pow_eq, Fintype.prod_sum]

/-- **Orthogonality of characters on `{0, …, m - 1} ^ ι`.** In a semifield, for a primitive `m`-th
root of unity `ζ` and multi-indices `α, β : ι → ℕ` with all entries strictly less than `m`, summing
`∏ i, (ζ ^ β i * (ζ⁻¹) ^ α i) ^ (j i : ℕ)` over `j : ι → Fin m` equals `m ^ card ι` when `β = α`
and `0` otherwise. -/
theorem sum_prod_pow_mul_inv_pow_eq {K : Type*} [Semifield K] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {ζ : K} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) {α β : ι → ℕ}
    (hα : ∀ i, α i < m) (hβ : ∀ i, β i < m) :
    ∑ j : ι → Fin m, ∏ i, (ζ ^ β i * (ζ⁻¹) ^ α i) ^ (j i : ℕ) =
      if β = α then (m : K) ^ Fintype.card ι else 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
    · simp [Subsingleton.elim β α]
    · exact absurd (hα i) (Nat.not_lt_zero _)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm0
  have hpow (i : ι) : ζ ^ β i * (ζ⁻¹) ^ α i = ζ ^ ((β i : ℤ) - α i) := by
    rw [zpow_sub₀ hζ0, zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow]
  simp_rw [hpow]
  rw [← Fintype.prod_sum (fun i (t : Fin m) ↦ (ζ ^ ((β i : ℤ) - α i)) ^ (t : ℕ))]
  simp_rw [hζ.sum_zpow_pow_eq]
  have hdvd (i : ι) : ((m : ℤ) ∣ (β i : ℤ) - α i) ↔ β i = α i :=
    ⟨fun h ↦ (Nat.modEq_iff_dvd.2 h).symm.eq_of_lt_of_lt (hβ i) (hα i), fun h ↦ by simp [h]⟩
  simp_rw [hdvd]
  split_ifs with hβα
  · simp [hβα]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hβα
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

end IsPrimitiveRoot
