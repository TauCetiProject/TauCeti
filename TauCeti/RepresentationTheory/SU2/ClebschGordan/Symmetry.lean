/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.ClebschGordan.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Symmetries of the Clebsch–Gordan coefficients

The Clebsch–Gordan coefficients `(j₁ m₁ j₂ m₂ | j₁ j₂ j m)` (`TauCeti.SU2.clebschGordan`) have
the symmetries of Edmonds [Edmonds, (3.5.14)–(3.5.17)]:

* `TauCeti.SU2.clebschGordan_swap`: exchanging the two spins,
  `(j₁ m₁ j₂ m₂ | j m) = (-1)^{j₁ + j₂ - j} (j₂ m₂ j₁ m₁ | j m)` [Edmonds, (3.5.14)];
* `TauCeti.SU2.clebschGordan_reflect`: reversing the magnetic quantum numbers,
  `(j₁ m₁ j₂ m₂ | j m) = (-1)^{j₁ + j₂ - j} (j₁ -m₁ j₂ -m₂ | j -m)` [Edmonds, (3.5.17)];
* `TauCeti.SU2.clebschGordan_rotate`: exchanging the second and the coupled spin,
  `(j₁ m₁ j₂ m₂ | j m) = (-1)^{j₁ - m₁} √((2j + 1)/(2j₂ + 1)) (j₁ m₁ j -m | j₂ -m₂)`
  [Edmonds, (3.5.15)].

Each is a substitution in Racah's sum: `z ↦ L - z` with `L = j₁ + j₂ - j` for the first two, and
`z ↦ j₁ - m₁ - z` for the third. In the encoding by doubled spins `d = 2j` and indices
`i = m + j`, the reversal `m ↦ -m` is `i ↦ d - i`.

## References

* [Edmonds] A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press,
  1957, §3.5. Equation numbers and pages refer to the 1957 printing.
-/

public section

namespace TauCeti.SU2

open Finset

/-- `(-1)^(n - z) = (-1)^n (-1)^z` for `z ≤ n`. -/
private theorem neg_one_pow_sub {n z : ℕ} (h : z ≤ n) :
    ((-1 : ℝ)) ^ (n - z) = (-1) ^ n * (-1) ^ z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, mul_comm ((-1 : ℝ) ^ z), mul_assoc, ← pow_add, ← two_mul,
    pow_mul]
  simp

/-- The Clebsch–Gordan coefficient vanishes off its support. -/
private theorem clebschGordan_eq_zero_of_not {d₁ d₂ d i₁ i₂ i : ℕ}
    (h : ¬(IsTriad d₁ d₂ d ∧ i₁ ≤ d₁ ∧ i₂ ≤ d₂ ∧ i ≤ d ∧
      2 * i + d₁ + d₂ = 2 * i₁ + 2 * i₂ + d)) :
    clebschGordan d₁ d₂ d i₁ i₂ i = 0 := by
  by_cases ht : IsTriad d₁ d₂ d
  swap; · exact clebschGordan_eq_zero_of_not_isTriad ht i₁ i₂ i
  by_cases h₁ : i₁ ≤ d₁
  swap; · exact clebschGordan_eq_zero_of_lt_left (not_le.1 h₁) i₂ i
  by_cases h₂ : i₂ ≤ d₂
  swap; · exact clebschGordan_eq_zero_of_lt_right (not_le.1 h₂) i₁ i
  by_cases hi : i ≤ d
  swap; · exact clebschGordan_eq_zero_of_lt (not_le.1 hi) i₁ i₂
  exact clebschGordan_eq_zero_of_ne fun hm ↦ h ⟨ht, h₁, h₂, hi, hm⟩

/-- The summand of Racah's sum at the reversed index `L - z`, `L = j₁ + j₂ - j`, is `(-1)^L` times
the summand with the two spins exchanged at `z`. -/
private theorem clebschGordanTerm_sub {d₁ d₂ d i₁ i₂ z : ℕ} (h₁ : i₁ ≤ d₁) (h₂ : i₂ ≤ d₂)
    (hz : z ≤ (d₁ + d₂ - d) / 2) :
    clebschGordanTerm d₁ d₂ d i₁ i₂ ((d₁ + d₂ - d) / 2 - z) =
      (-1) ^ ((d₁ + d₂ - d) / 2) * clebschGordanTerm d₂ d₁ d i₂ i₁ z := by
  by_cases hc : (d₂ + d₁ - d) / 2 ≤ z + i₂ ∧ (d₂ + d₁ - d) / 2 ≤ z + (d₁ - i₁) ∧
      z ≤ d₂ - i₂ ∧ z ≤ i₁
  · rw [clebschGordanTerm_eq (a := z) (b := z + (d₁ - i₁) - (d₂ + d₁ - d) / 2)
      (c := z + i₂ - (d₂ + d₁ - d) / 2) (e := i₁ - z) (f := d₂ - i₂ - z)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      clebschGordanTerm_eq rfl rfl rfl rfl rfl hc, neg_one_pow_sub hz]
    simp only [Nat.add_comm d₂ d₁]
    push_cast
    ring
  · rw [clebschGordanTerm_eq_zero hc, clebschGordanTerm_eq_zero (by omega), mul_zero]

/-- Racah's sum with the two spins exchanged, by the substitution `z ↦ L - z`. -/
private theorem sum_clebschGordanTerm_swap {d₁ d₂ d i₁ i₂ : ℕ} (h₁ : i₁ ≤ d₁) (h₂ : i₂ ≤ d₂) :
    ∑ z ∈ range ((d₁ + d₂ - d) / 2 + 1), clebschGordanTerm d₁ d₂ d i₁ i₂ z =
      (-1) ^ ((d₁ + d₂ - d) / 2) *
        ∑ z ∈ range ((d₂ + d₁ - d) / 2 + 1), clebschGordanTerm d₂ d₁ d i₂ i₁ z := by
  rw [← sum_range_reflect, Nat.add_comm d₂ d₁, mul_sum]
  refine sum_congr rfl fun z hz ↦ ?_
  rw [Nat.add_sub_cancel]
  exact clebschGordanTerm_sub h₁ h₂ (Nat.lt_succ_iff.1 (mem_range.1 hz))

/-- **Exchange of the two spins** (Edmonds (3.5.14)):
`(j₁ m₁ j₂ m₂ | j m) = (-1)^{j₁ + j₂ - j} (j₂ m₂ j₁ m₁ | j m)`. -/
theorem clebschGordan_swap (d₁ d₂ d i₁ i₂ i : ℕ) :
    clebschGordan d₁ d₂ d i₁ i₂ i =
      (-1) ^ ((d₁ + d₂ - d) / 2) * clebschGordan d₂ d₁ d i₂ i₁ i := by
  by_cases hs : IsTriad d₁ d₂ d ∧ i₁ ≤ d₁ ∧ i₂ ≤ d₂ ∧ i ≤ d ∧
      2 * i + d₁ + d₂ = 2 * i₁ + 2 * i₂ + d
  · obtain ⟨ht, h₁, h₂, hi, hm⟩ := hs
    rw [clebschGordan_of_isTriad ht h₁ h₂ hi hm,
      clebschGordan_of_isTriad ((isTriad_comm _ _ _).1 ht) h₂ h₁ hi (by omega),
      sum_clebschGordanTerm_swap h₁ h₂, clebschGordanPrefactor_def, clebschGordanPrefactor_def,
      Nat.add_comm d₂ d₁]
    push_cast
    ring_nf
  · rw [clebschGordan_eq_zero_of_not hs, clebschGordan_eq_zero_of_not, mul_zero]
    exact fun h' ↦ hs ⟨(isTriad_comm _ _ _).2 h'.1, h'.2.2.1, h'.2.1, h'.2.2.2.1, by omega⟩

/-- The summand of Racah's sum with the two spins exchanged is the summand with the magnetic
quantum numbers reversed. -/
private theorem clebschGordanTerm_swap_eq_reflect {d₁ d₂ d i₁ i₂ z : ℕ} (h₁ : i₁ ≤ d₁)
    (h₂ : i₂ ≤ d₂) :
    clebschGordanTerm d₂ d₁ d i₂ i₁ z = clebschGordanTerm d₁ d₂ d (d₁ - i₁) (d₂ - i₂) z := by
  by_cases hc : (d₂ + d₁ - d) / 2 ≤ z + i₂ ∧ (d₂ + d₁ - d) / 2 ≤ z + (d₁ - i₁) ∧
      z ≤ d₂ - i₂ ∧ z ≤ i₁
  · rw [clebschGordanTerm_eq rfl rfl rfl rfl rfl hc,
      clebschGordanTerm_eq (a := (d₂ + d₁ - d) / 2 - z) (b := i₁ - z) (c := d₂ - i₂ - z)
      (e := z + (d₁ - i₁) - (d₂ + d₁ - d) / 2) (f := z + i₂ - (d₂ + d₁ - d) / 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    push_cast
    ring
  · rw [clebschGordanTerm_eq_zero hc, clebschGordanTerm_eq_zero (by omega)]

/-- **Reversal of the magnetic quantum numbers** (Edmonds (3.5.17)):
`(j₁ m₁ j₂ m₂ | j m) = (-1)^{j₁ + j₂ - j} (j₁ -m₁ j₂ -m₂ | j -m)`. -/
theorem clebschGordan_reflect {d₁ d₂ d i₁ i₂ i : ℕ} (h₁ : i₁ ≤ d₁) (h₂ : i₂ ≤ d₂) (h : i ≤ d) :
    clebschGordan d₁ d₂ d i₁ i₂ i =
      (-1) ^ ((d₁ + d₂ - d) / 2) * clebschGordan d₁ d₂ d (d₁ - i₁) (d₂ - i₂) (d - i) := by
  by_cases hs : IsTriad d₁ d₂ d ∧ 2 * i + d₁ + d₂ = 2 * i₁ + 2 * i₂ + d
  · obtain ⟨ht, hm⟩ := hs
    rw [clebschGordan_of_isTriad ht h₁ h₂ h hm,
      clebschGordan_of_isTriad ht (Nat.sub_le _ _) (Nat.sub_le _ _) (Nat.sub_le _ _) (by omega),
      sum_clebschGordanTerm_swap h₁ h₂, Nat.add_comm d₂ d₁]
    simp only [clebschGordanTerm_swap_eq_reflect h₁ h₂]
    rw [clebschGordanPrefactor_def, clebschGordanPrefactor_def, Nat.sub_sub_self h₁,
      Nat.sub_sub_self h₂, Nat.sub_sub_self h]
    push_cast
    ring_nf
  · rw [clebschGordan_eq_zero_of_not (by tauto), clebschGordan_eq_zero_of_not, mul_zero]
    exact fun h' ↦ hs ⟨h'.1, by have := h'.2.2.2.2; omega⟩

/-- The summand of Racah's sum at `z` is `(-1)^{j₁ - m₁}` times the summand for the exchanged
second and coupled spins at `j₁ - m₁ - z`. -/
private theorem clebschGordanTerm_rotate {d₁ d₂ d i₁ i₂ i z : ℕ} (ht : IsTriad d₁ d₂ d)
    (h₁ : i₁ ≤ d₁) (h₂ : i₂ ≤ d₂) (h : i ≤ d) (hm : 2 * i + d₁ + d₂ = 2 * i₁ + 2 * i₂ + d)
    (hz : z ≤ (d₁ + d₂ - d) / 2)
    (hc : (d₁ + d₂ - d) / 2 ≤ z + i₁ ∧ (d₁ + d₂ - d) / 2 ≤ z + (d₂ - i₂) ∧ z ≤ d₁ - i₁ ∧
      z ≤ i₂) :
    clebschGordanTerm d₁ d₂ d i₁ i₂ z =
      (-1) ^ (d₁ - i₁) * clebschGordanTerm d₁ d d₂ i₁ (d - i) (d₁ - i₁ - z) := by
  rw [isTriad_iff, Nat.even_iff] at ht
  have ha : (d₁ + d - d₂) / 2 - (d₁ - i₁ - z) = z + i₁ - (d₁ + d₂ - d) / 2 := by omega
  have hb : d₁ - i₁ - (d₁ - i₁ - z) = z := by omega
  have hc' : d - i - (d₁ - i₁ - z) = z + (d₂ - i₂) - (d₁ + d₂ - d) / 2 := by omega
  have he : d₁ - i₁ - z + i₁ - (d₁ + d - d₂) / 2 = (d₁ + d₂ - d) / 2 - z := by omega
  have hf : d₁ - i₁ - z + (d - (d - i)) - (d₁ + d - d₂) / 2 = i₂ - z := by omega
  have hcond : (d₁ + d - d₂) / 2 ≤ d₁ - i₁ - z + i₁ ∧
      (d₁ + d - d₂) / 2 ≤ d₁ - i₁ - z + (d - (d - i)) ∧ d₁ - i₁ - z ≤ d₁ - i₁ ∧
        d₁ - i₁ - z ≤ d - i := by omega
  rw [clebschGordanTerm_eq rfl rfl rfl rfl rfl hc, clebschGordanTerm_eq ha hb hc' he hf hcond,
    neg_one_pow_sub hc.2.2.1]
  push_cast
  ring_nf
  rw [pow_mul']
  norm_num

/-- Racah's sum with the second and the coupled spin exchanged, by the substitution
`z ↦ j₁ - m₁ - z`. -/
private theorem sum_clebschGordanTerm_rotate {d₁ d₂ d i₁ i₂ i : ℕ} (ht : IsTriad d₁ d₂ d)
    (h₁ : i₁ ≤ d₁) (h₂ : i₂ ≤ d₂) (h : i ≤ d) (hm : 2 * i + d₁ + d₂ = 2 * i₁ + 2 * i₂ + d) :
    ∑ z ∈ range ((d₁ + d₂ - d) / 2 + 1), clebschGordanTerm d₁ d₂ d i₁ i₂ z =
      (-1) ^ (d₁ - i₁) * ∑ w ∈ range ((d₁ + d - d₂) / 2 + 1),
        clebschGordanTerm d₁ d d₂ i₁ (d - i) w := by
  have ht' := ht
  rw [isTriad_iff, Nat.even_iff] at ht'
  have hsupp {d₁ d₂ d i₁ i₂ z : ℕ} (hz : clebschGordanTerm d₁ d₂ d i₁ i₂ z ≠ 0) :
      (d₁ + d₂ - d) / 2 ≤ z + i₁ ∧ (d₁ + d₂ - d) / 2 ≤ z + (d₂ - i₂) ∧ z ≤ d₁ - i₁ ∧
        z ≤ i₂ := not_not.1 (mt clebschGordanTerm_eq_zero hz)
  rw [mul_sum]
  refine sum_bij_ne_zero (fun z _ _ ↦ d₁ - i₁ - z) (fun z _ hz ↦ ?_) (fun z _ hz z' _ hz' he ↦ ?_)
    (fun w hw' hw ↦ ?_) (fun z hz' hz ↦ clebschGordanTerm_rotate ht h₁ h₂ h hm
      (Nat.lt_succ_iff.1 (mem_range.1 hz')) (hsupp hz))
  · have := hsupp hz
    exact mem_range.2 (by omega)
  · have := hsupp hz
    have := hsupp hz'
    omega
  · have hc := hsupp (right_ne_zero_of_mul hw)
    have := Nat.lt_succ_iff.1 (mem_range.1 hw')
    have hz : d₁ - i₁ - (d₁ - i₁ - w) = w := by omega
    have hc' : (d₁ + d₂ - d) / 2 ≤ (d₁ - i₁ - w) + i₁ ∧
        (d₁ + d₂ - d) / 2 ≤ (d₁ - i₁ - w) + (d₂ - i₂) ∧ d₁ - i₁ - w ≤ d₁ - i₁ ∧
          d₁ - i₁ - w ≤ i₂ := by omega
    refine ⟨d₁ - i₁ - w, mem_range.2 (by omega), ?_, hz⟩
    rw [clebschGordanTerm_rotate ht h₁ h₂ h hm (by omega) hc', hz]
    exact hw

/-- **Exchange of the second and the coupled spin** (Edmonds (3.5.15)):
`(j₁ m₁ j₂ m₂ | j₃ m₃) = (-1)^{j₁ - m₁} √((2j₃ + 1)/(2j₂ + 1)) (j₁ m₁ j₃ -m₃ | j₂ -m₂)`. -/
theorem clebschGordan_rotate {d₁ d₂ d i₁ i₂ i : ℕ} (h₂ : i₂ ≤ d₂) (h : i ≤ d) :
    clebschGordan d₁ d₂ d i₁ i₂ i =
      (-1) ^ (d₁ - i₁) * Real.sqrt ((d + 1) / (d₂ + 1)) *
        clebschGordan d₁ d d₂ i₁ (d - i) (d₂ - i₂) := by
  by_cases h₁ : i₁ ≤ d₁
  swap
  · rw [clebschGordan_eq_zero_of_lt_left (not_le.1 h₁), clebschGordan_eq_zero_of_lt_left
      (not_le.1 h₁), mul_zero]
  have htr : IsTriad d₁ d₂ d ↔ IsTriad d₁ d d₂ := by
    simp only [isTriad_iff, Nat.even_iff]
    omega
  by_cases hs : IsTriad d₁ d₂ d ∧ 2 * i + d₁ + d₂ = 2 * i₁ + 2 * i₂ + d
  · obtain ⟨ht, hm⟩ := hs
    have ht' := ht
    rw [isTriad_iff, Nat.even_iff] at ht'
    rw [clebschGordan_of_isTriad ht h₁ h₂ h hm,
      clebschGordan_of_isTriad (htr.1 ht) h₁ (Nat.sub_le _ _) (Nat.sub_le _ _) (by omega),
      sum_clebschGordanTerm_rotate ht h₁ h₂ h hm]
    have hP : clebschGordanPrefactor d₁ d₂ d i₁ i₂ i =
        (d + 1) / (d₂ + 1) * clebschGordanPrefactor d₁ d d₂ i₁ (d - i) (d₂ - i₂) := by
      rw [clebschGordanPrefactor_def, clebschGordanPrefactor_def, Nat.sub_sub_self h,
        Nat.sub_sub_self h₂, Nat.add_right_comm d₁ d d₂, Nat.add_comm d d₂]
      push_cast
      field_simp
    rw [hP, Real.sqrt_mul (by positivity)]
    ring
  · rw [clebschGordan_eq_zero_of_not (by tauto), clebschGordan_eq_zero_of_not, mul_zero]
    exact fun h' ↦ hs ⟨htr.2 h'.1, by have := h'.2.2.2.2; omega⟩

end TauCeti.SU2
