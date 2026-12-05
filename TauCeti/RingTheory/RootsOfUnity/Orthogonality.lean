/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Orthogonality of the characters of `ℤ ⧸ m`

For a primitive `m`-th root of unity `ζ`, the maps `a ↦ (ζ ^ e) ^ a` are the characters of
`ℤ ⧸ m`. This file records their orthogonality: summing `(ζ ^ e) ^ a` over `a < m` gives `m` when
`m ∣ e` and `0` otherwise, for natural and for integral exponents `e`, and the analogous
statements for products over several variables.

## Main results

* `IsPrimitiveRoot.sum_pow_pow_eq`: in a commutative semiring with cancellation of nonzero
  factors, `∑ a : Fin m, (ζ ^ e) ^ a` is `m` if `m ∣ e`, and zero otherwise.
* `IsPrimitiveRoot.sum_zpow_pow_eq`: the same for an integral exponent `e`, in a semifield.
* `IsPrimitiveRoot.sum_prod_pow_pow_eq`: the version in several variables, summing
  `∏ᵢ (ζ ^ eᵢ) ^ jᵢ` over `j : ι → Fin m`.
* `IsPrimitiveRoot.sum_prod_pow_mul_inv_pow_eq`: in a semifield, for multi-indices `α, β` with
  entries below `m`, summing `∏ᵢ (ζ ^ βᵢ * ζ⁻¹ ^ αᵢ) ^ jᵢ` over `j : ι → Fin m` gives `m ^ card ι`
  when `β = α` and zero otherwise.
* `IsPrimitiveRoot.natCast_mul_sum_range_mul_add`: the roots-of-unity filter of a residue class,
  `m ∑_{n < N} f (m n + r) = ∑_{k < m} ζ ^ (k (m - r)) ∑_{j < m N} ζ ^ (k j) f j` for `r < m`.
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

/-- **Orthogonality of characters, for an integral exponent.** In a semifield, the sum of the
powers `(ζ ^ e) ^ a` over `a < m` of a primitive `m`-th root of unity `ζ` is `m` if `m` divides the
integer `e`, and zero otherwise. -/
theorem sum_zpow_pow_eq {K : Type*} [Semifield K] {ζ : K} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (e : ℤ) :
    ∑ a : Fin m, (ζ ^ e) ^ (a : ℕ) = if (m : ℤ) ∣ e then (m : K) else 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hr : (e % m).toNat = e % m := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  -- Reduce the exponent modulo `m`, where `ζ ^ m = 1`.
  have he : ζ ^ e = ζ ^ (e % m).toNat := by
    conv_lhs => rw [← Int.mul_ediv_add_emod e m]
    rw [zpow_add₀ (hζ.ne_zero hm.ne'), zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow, one_mul]
    nth_rw 1 [← hr]
    rw [zpow_natCast]
  rw [he, hζ.sum_pow_pow_eq]
  simp only [← Int.natCast_dvd_natCast, hr, Int.dvd_iff_emod_eq_zero, Int.emod_emod]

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

/-- **Filtering a residue class by roots of unity.** In a commutative semiring in which nonzero
factors cancel, for a primitive `m`-th root of unity `ζ`, a residue `r < m` and any `f : ℕ → R`,
`m ∑_{n < N} f (m n + r) = ∑_{k < m} ζ ^ (k (m - r)) ∑_{j < m N} ζ ^ (k j) f j`: the inner sums
over `k` pick out the indices `j ≡ r` modulo `m`. -/
theorem natCast_mul_sum_range_mul_add {ζ : R} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (f : ℕ → R)
    {r : ℕ} (hr : r < m) (N : ℕ) :
    (m : R) * ∑ n ∈ Finset.range N, f (m * n + r) =
      ∑ k ∈ Finset.range m, ζ ^ (k * (m - r)) *
        ∑ j ∈ Finset.range (m * N), ζ ^ (k * j) * f j := by
  have hswap : ∑ k ∈ Finset.range m, ζ ^ (k * (m - r)) *
      ∑ j ∈ Finset.range (m * N), ζ ^ (k * j) * f j =
        ∑ j ∈ Finset.range (m * N), if m ∣ j + (m - r) then (m : R) * f j else 0 := by
    calc ∑ k ∈ Finset.range m, ζ ^ (k * (m - r)) * ∑ j ∈ Finset.range (m * N), ζ ^ (k * j) * f j
        = ∑ j ∈ Finset.range (m * N), (∑ k ∈ Finset.range m, (ζ ^ (j + (m - r))) ^ k) * f j := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← mul_assoc, ← pow_add, ← pow_mul]
          ring_nf
      _ = _ := by
          simp only [← Fin.sum_univ_eq_sum_range, hζ.sum_pow_pow_eq, ite_mul, zero_mul]
  rw [hswap]
  clear hswap
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.mul_succ, Finset.sum_range_add _ (m * N) m]
    congr 1
    rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.2 hr)]
    · rw [ite_eq_left ⟨N + 1, by rw [Nat.mul_succ]; omega⟩]
    · intro j hj hjr
      rw [ite_eq_right]
      rintro ⟨c, hc⟩
      have hj := Finset.mem_range.1 hj
      -- `m N + j + (m - r)` lies strictly between `m N` and `m N + 2 m`, so it is `m (N + 1)`
      rcases Nat.lt_or_ge c (N + 1) with h | h
      · have := Nat.mul_le_mul_left m (Nat.lt_succ_iff.1 h)
        omega
      rcases Nat.lt_or_ge c (N + 2) with h' | h'
      · obtain rfl : c = N + 1 := by omega
        rw [Nat.mul_succ] at hc
        omega
      · have := Nat.mul_le_mul_left m h'
        rw [Nat.mul_add] at this
        omega

end IsPrimitiveRoot
