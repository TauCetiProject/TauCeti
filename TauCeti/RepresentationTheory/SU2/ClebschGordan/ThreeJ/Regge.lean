/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.ClebschGordan.ThreeJ.Basic

/-!
# The Regge symmetries of the 3-j symbol

Besides the permutations of its columns and the reversal of its magnetic quantum numbers, the 3-j
symbol `(j₁ j₂ j₃; m₁ m₂ m₃)` has the two Regge symmetries (DLMF 34.3.11, 34.3.12), without sign:
`(j₁ j₂ j₃; m₁ m₂ m₃)` equals
`(j₁ ½(j₂+j₃+m₁) ½(j₂+j₃-m₁); j₂-j₃ ½(j₃-j₂+m₁)+m₂ ½(j₃-j₂+m₁)+m₃)` and
`(½(j₁+j₂-m₃) ½(j₂+j₃-m₁) ½(j₁+j₃-m₂); j₃-½(j₁+j₂+m₃) j₁-½(j₂+j₃+m₁) j₂-½(j₁+j₃+m₂))`.
In terms of the Regge square
`[[-j₁+j₂+j₃, j₁-j₂+j₃, j₁+j₂-j₃], [j₁-m₁, j₂-m₂, j₃-m₃], [j₁+m₁, j₂+m₂, j₃+m₃]]`, whose rows
and columns all sum to `J = j₁ + j₂ + j₃`, the first is the transposition of the square and the
second the cyclic permutation of its rows together with the cyclic permutation of its columns.
With the permutations of the columns and the reversal they generate the group of 72 operations
under which the 3-j symbol is invariant up to the sign `(-1)^J` [Vilenkin–Klimyk, §8.2.2].

## Conventions

As in `TauCeti.SU2.threeJ`, the spin `j_r = d_r / 2` is given by its double `d_r : ℕ` and the
magnetic quantum number `m_r = i_r - d_r / 2` by its index `i_r`. In these labels the entries of the
Regge square are `(d₂ + d₃ - d₁) / 2`, `(d₁ + d₃ - d₂) / 2`, `(d₁ + d₂ - d₃) / 2`, the
`d_r - i_r` and the `i_r`, and the symbols on the right are written with natural-number
arguments.

## Main results

* `TauCeti.SU2.threeJ_regge_transpose`: DLMF 34.3.11, the transposition of the Regge square, for
  `m₁ + m₂ + m₃ = 0`.
* `TauCeti.SU2.threeJ_regge_cycle`: DLMF 34.3.12, the cyclic permutation of the rows and the
  columns of the Regge square, for an admissible triple `(j₁, j₂, j₃)` and `m₁ + m₂ + m₃ = 0`.

## Implementation notes

Racah's sum (`TauCeti.SU2.threeJ_eq_racahSum`) is rewritten as a sum over all integers `s` of
`(-1)^s / Π_r (x_r - s)! Π_r (s - y_r)!`, with reciprocal factorials vanishing at negative
arguments. Its prefactor is the square root of the product of the factorials of the nine entries
of the Regge square over `(J + 1)!`. Under each Regge symmetry the nine entries are permuted, and
the sum is unchanged up to a permutation of its arguments and an integer shift of `s`.

The statements and the route through the symmetric form of Racah's sum follow
`DLMF/WignerSymbols/ThreeJ.lean` (`wigner3j_regge₁`, `wigner3j_regge₂`) and
`DLMF/WignerSymbols/ThreeJSymmetric.lean` of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), adapted to the doubled-spin labels of Tau Ceti.

## References

* NIST Digital Library of Mathematical Functions, 34.3.11–34.3.12, <https://dlmf.nist.gov/34.3>.
* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §8.2.2, p. 505.
-/

public section

noncomputable section

namespace TauCeti.SU2

open Finset

/-! ### Racah's sum over all integers -/

/-- The reciprocal factorial `1 / n!` of an integer `n`, and `0` for `n < 0`. -/
private def invFactorial (n : ℤ) : ℝ :=
  if 0 ≤ n then ((n.toNat.factorial : ℕ) : ℝ)⁻¹ else 0

private theorem invFactorial_natCast (n : ℕ) : invFactorial n = ((n.factorial : ℕ) : ℝ)⁻¹ := by
  simp only [invFactorial, Nat.cast_nonneg, ite_true, Int.toNat_natCast]

/-- The summand `(-1)^s / Π_r (x_r - s)! Π_r (s - y_r)!` of Racah's sum in symmetric form. -/
private def symmetricRacahTerm (x₁ x₂ x₃ y₁ y₂ y₃ s : ℤ) : ℝ :=
  (-1 : ℝ) ^ s * (invFactorial (x₁ - s) * invFactorial (x₂ - s) * invFactorial (x₃ - s) *
    (invFactorial (s - y₁) * invFactorial (s - y₂) * invFactorial (s - y₃)))

/-- Racah's sum in symmetric form, over all integers `s`; finitely many terms are nonzero. -/
private def symmetricRacahSum (x₁ x₂ x₃ y₁ y₂ y₃ : ℤ) : ℝ :=
  ∑ᶠ s : ℤ, symmetricRacahTerm x₁ x₂ x₃ y₁ y₂ y₃ s

private theorem symmetricRacahTerm_ne_zero {x₁ x₂ x₃ y₁ y₂ y₃ s : ℤ}
    (h : symmetricRacahTerm x₁ x₂ x₃ y₁ y₂ y₃ s ≠ 0) :
    0 ≤ x₁ - s ∧ 0 ≤ x₂ - s ∧ 0 ≤ x₃ - s ∧ 0 ≤ s - y₁ ∧ 0 ≤ s - y₂ ∧ 0 ≤ s - y₃ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> by_contra hn <;>
    simp only [symmetricRacahTerm, invFactorial, hn, ite_false, mul_zero, zero_mul, ne_eq,
      not_true_eq_false] at h

/-- Shifting all arguments by an integer `t` multiplies the sum by `(-1)^t`. -/
private theorem symmetricRacahSum_add (x₁ x₂ x₃ y₁ y₂ y₃ t : ℤ) :
    symmetricRacahSum (x₁ + t) (x₂ + t) (x₃ + t) (y₁ + t) (y₂ + t) (y₃ + t) =
      (-1 : ℝ) ^ t * symmetricRacahSum x₁ x₂ x₃ y₁ y₂ y₃ := by
  rw [symmetricRacahSum, symmetricRacahSum, ← finsum_comp_equiv (Equiv.addRight t), mul_finsum]
  refine finsum_congr fun s ↦ ?_
  simp only [Equiv.coe_addRight, symmetricRacahTerm, add_sub_add_right_eq_sub,
    zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  ring

/-- The sum in Racah's formula for the 3-j symbol is the symmetric sum with
`x = (L, d₁ - i₁, i₂)` and `y = (0, L - i₁, L - (d₂ - i₂))`, `L = (d₁ + d₂ - d₃) / 2`. -/
private theorem sum_clebschGordanTerm_eq_symmetricRacahSum {d₁ d₂ d₃ i₁ i₂ : ℕ} (h₁ : i₁ ≤ d₁)
    (h₂ : i₂ ≤ d₂) :
    ∑ z ∈ range ((d₁ + d₂ - d₃) / 2 + 1), clebschGordanTerm d₁ d₂ d₃ i₁ i₂ z =
      symmetricRacahSum ((d₁ + d₂ - d₃) / 2 : ℕ) ((d₁ : ℤ) - i₁) i₂ 0
        (((d₁ + d₂ - d₃) / 2 : ℕ) - i₁) (((d₁ + d₂ - d₃) / 2 : ℕ) - ((d₂ : ℤ) - i₂)) := by
  rw [symmetricRacahSum, finsum_eq_sum_of_support_subset _
    (s := (range ((d₁ + d₂ - d₃) / 2 + 1)).map Nat.castEmbedding) ?_, sum_map]
  · refine sum_congr rfl fun z hz ↦ ?_
    have hz' := mem_range.1 hz
    simp only [Nat.castEmbedding_apply]
    by_cases hc : (d₁ + d₂ - d₃) / 2 ≤ z + i₁ ∧ (d₁ + d₂ - d₃) / 2 ≤ z + (d₂ - i₂) ∧
        z ≤ d₁ - i₁ ∧ z ≤ i₂
    · rw [clebschGordanTerm_eq rfl rfl rfl rfl rfl hc, symmetricRacahTerm,
        show (((d₁ + d₂ - d₃) / 2 : ℕ) : ℤ) - z = (((d₁ + d₂ - d₃) / 2 - z : ℕ) : ℤ) by omega,
        show (d₁ : ℤ) - i₁ - z = ((d₁ - i₁ - z : ℕ) : ℤ) by omega,
        show (i₂ : ℤ) - z = ((i₂ - z : ℕ) : ℤ) by omega, sub_zero,
        show (z : ℤ) - ((((d₁ + d₂ - d₃) / 2 : ℕ) : ℤ) - i₁) =
          ((z + i₁ - (d₁ + d₂ - d₃) / 2 : ℕ) : ℤ) by omega,
        show (z : ℤ) - ((((d₁ + d₂ - d₃) / 2 : ℕ) : ℤ) - ((d₂ : ℤ) - i₂)) =
          ((z + (d₂ - i₂) - (d₁ + d₂ - d₃) / 2 : ℕ) : ℤ) by omega]
      simp only [invFactorial_natCast, zpow_natCast, Nat.cast_mul, div_eq_mul_inv, mul_inv]
      ring
    · rw [clebschGordanTerm_eq_zero hc]
      by_contra hne
      have := symmetricRacahTerm_ne_zero (Ne.symm hne)
      exact hc (by omega)
  · intro s hs
    have := symmetricRacahTerm_ne_zero hs
    simp only [coe_map, Nat.castEmbedding_apply, coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨s.toNat, by omega, by omega⟩

/-- The symmetric sum is invariant under the exchange of its first two `y` arguments. -/
private theorem symmetricRacahSum_swap_y (x₁ x₂ x₃ y₁ y₂ y₃ : ℤ) :
    symmetricRacahSum x₁ x₂ x₃ y₁ y₂ y₃ = symmetricRacahSum x₁ x₂ x₃ y₂ y₁ y₃ :=
  finsum_congr fun _ ↦ by simp only [symmetricRacahTerm]; ring

/-- The symmetric sum is invariant under the cyclic permutation of its `x` arguments. -/
private theorem symmetricRacahSum_cycle_x (x₁ x₂ x₃ y₁ y₂ y₃ : ℤ) :
    symmetricRacahSum x₁ x₂ x₃ y₁ y₂ y₃ = symmetricRacahSum x₂ x₃ x₁ y₁ y₂ y₃ :=
  finsum_congr fun _ ↦ by simp only [symmetricRacahTerm]; ring

/-- **Racah's formula in Regge form**: on the support, the 3-j symbol is
`(-1)^{R₀₀ + R₁₂}` times the square root of the product `P` of the factorials of the nine entries
of the Regge square over `(J + 1)!`, times the symmetric sum. The entries are passed as the
natural numbers `a_r` (first row), `b_r = d_r - i_r` and `i_r`, and `J = (d₁ + d₂ + d₃) / 2`. -/
private theorem threeJ_eq_sqrt_mul_symmetricRacahSum {d₁ d₂ d₃ i₁ i₂ i₃ a₁ a₂ a₃ b₁ b₂ b₃ J P : ℕ}
    (h : IsTriad d₁ d₂ d₃) (h₁ : i₁ ≤ d₁) (h₂ : i₂ ≤ d₂)
    (hm : 2 * (i₁ + i₂ + i₃) = d₁ + d₂ + d₃) (ha₁ : (d₂ + d₃ - d₁) / 2 = a₁)
    (ha₂ : (d₁ + d₃ - d₂) / 2 = a₂) (ha₃ : (d₁ + d₂ - d₃) / 2 = a₃) (hb₁ : d₁ - i₁ = b₁)
    (hb₂ : d₂ - i₂ = b₂) (hb₃ : d₃ - i₃ = b₃) (hJ : (d₁ + d₂ + d₃) / 2 = J)
    (hP : a₁.factorial * a₂.factorial * a₃.factorial * i₁.factorial * b₁.factorial *
      i₂.factorial * b₂.factorial * i₃.factorial * b₃.factorial = P) :
    threeJ d₁ d₂ d₃ i₁ i₂ i₃ = (-1) ^ (a₁ + b₃) *
      Real.sqrt ((P : ℝ) / ((J + 1).factorial : ℕ)) *
      symmetricRacahSum a₃ b₁ i₂ 0 ((a₃ : ℤ) - i₁) ((a₃ : ℤ) - b₂) := by
  obtain ⟨_, _, _, r, hr⟩ := isTriad_iff.1 h
  by_cases h₃ : i₃ ≤ d₃
  swap
  · -- for `i₃ > d₃` no term of the sum survives: it would need `L ≤ i₁ + i₂`
    have hS : symmetricRacahSum a₃ b₁ i₂ 0 ((a₃ : ℤ) - i₁) ((a₃ : ℤ) - b₂) = 0 :=
      finsum_eq_zero_of_forall_eq_zero fun s ↦ by_contra fun hne ↦ by
        have := symmetricRacahTerm_ne_zero hne
        omega
    rw [threeJ_eq_zero_of_notMem_support fun h' ↦ h₃ h'.2.2.2.1, hS, mul_zero]
  have hsqrt : triangleCoefficient d₁ d₂ d₃ * Real.sqrt ((i₁.factorial * (d₁ - i₁).factorial *
      i₂.factorial * (d₂ - i₂).factorial * i₃.factorial * (d₃ - i₃).factorial : ℕ) : ℝ) =
      Real.sqrt ((P : ℝ) / ((J + 1).factorial : ℕ)) := by
    rw [triangleCoefficient_def, ← Real.sqrt_mul (by positivity), ← hP, ← ha₁, ← ha₂, ← ha₃,
      ← hb₁, ← hb₂, ← hb₃, ← hJ]
    congr 1
    push_cast
    ring
  have hsign : (-1 : ℝ) ^ ((d₁ + d₃ - d₂) / 2 + 2 * d₃ - i₃) = (-1) ^ (a₁ + b₃) :=
    neg_one_pow_congr (by rw [Nat.even_iff, Nat.even_iff]; omega)
  rw [threeJ_eq_racahSum h h₁ h₂ hm, sum_clebschGordanTerm_eq_symmetricRacahSum h₁ h₂, hsign,
    ← hsqrt, ha₃, ← hb₁, ← hb₂, Nat.cast_sub h₁, Nat.cast_sub h₂]
  ring

/-- Off the support both sides of a Regge symmetry vanish: if the right side is in its support,
so is the left side. -/
private theorem threeJ_eq_threeJ_of_support_imp {d₁ d₂ d₃ i₁ i₂ i₃ d₁' d₂' d₃' i₁' i₂' i₃' : ℕ}
    (hs : ¬(IsTriad d₁ d₂ d₃ ∧ i₁ ≤ d₁ ∧ i₂ ≤ d₂ ∧ i₃ ≤ d₃ ∧ 2 * (i₁ + i₂ + i₃) = d₁ + d₂ + d₃))
    (himp : IsTriad d₁' d₂' d₃' ∧ i₁' ≤ d₁' ∧ i₂' ≤ d₂' ∧ i₃' ≤ d₃' ∧
      2 * (i₁' + i₂' + i₃') = d₁' + d₂' + d₃' →
      IsTriad d₁ d₂ d₃ ∧ i₁ ≤ d₁ ∧ i₂ ≤ d₂ ∧ i₃ ≤ d₃ ∧ 2 * (i₁ + i₂ + i₃) = d₁ + d₂ + d₃) :
    threeJ d₁ d₂ d₃ i₁ i₂ i₃ = threeJ d₁' d₂' d₃' i₁' i₂' i₃' := by
  rw [threeJ_eq_zero_of_notMem_support hs, threeJ_eq_zero_of_notMem_support (mt himp hs)]

/-! ### The Regge symmetries -/

/-- **Regge symmetry, transposition of the Regge square** (DLMF 34.3.11): for
`m₁ + m₂ + m₃ = 0`,
`(j₁ j₂ j₃; m₁ m₂ m₃) = (j₁ ½(j₂+j₃+m₁) ½(j₂+j₃-m₁); j₂-j₃ ½(j₃-j₂+m₁)+m₂ ½(j₃-j₂+m₁)+m₃)`,
without sign. In labels the spins on the right are `d₁`, `(d₂ + d₃ - d₁) / 2 + i₁` and
`(d₁ + d₂ + d₃) / 2 - i₁`, with indices `(d₁ + d₂ - d₃) / 2`, `d₃ - i₃` and `i₃`. Off the support
of the left side both sides are `0`. -/
theorem threeJ_regge_transpose {d₁ d₂ d₃ i₁ i₂ i₃ : ℕ} (hm : 2 * (i₁ + i₂ + i₃) = d₁ + d₂ + d₃) :
    threeJ d₁ d₂ d₃ i₁ i₂ i₃ =
      threeJ d₁ ((d₂ + d₃ - d₁) / 2 + i₁) ((d₁ + d₂ + d₃) / 2 - i₁) ((d₁ + d₂ - d₃) / 2)
        (d₃ - i₃) i₃ := by
  by_cases hs : IsTriad d₁ d₂ d₃ ∧ i₁ ≤ d₁ ∧ i₂ ≤ d₂ ∧ i₃ ≤ d₃
  · obtain ⟨h, h₁, h₂, h₃⟩ := hs
    obtain ⟨_, _, _, r, hr⟩ := isTriad_iff.1 h
    have h' : IsTriad d₁ ((d₂ + d₃ - d₁) / 2 + i₁) ((d₁ + d₂ + d₃) / 2 - i₁) :=
      isTriad_iff.2 ⟨by omega, by omega, by omega, Nat.even_iff.2 (by omega)⟩
    -- the transposed square has the same nine entries
    rw [threeJ_eq_sqrt_mul_symmetricRacahSum h h₁ h₂ hm rfl rfl rfl rfl rfl rfl rfl rfl,
      threeJ_eq_sqrt_mul_symmetricRacahSum h' (by omega) (by omega) (by omega)
        (i₁ := (d₁ + d₂ - d₃) / 2) (i₂ := d₃ - i₃) (i₃ := i₃) (a₁ := (d₂ + d₃ - d₁) / 2)
        (a₂ := d₁ - i₁) (a₃ := i₁) (b₁ := (d₁ + d₃ - d₂) / 2) (b₂ := d₂ - i₂) (b₃ := i₂)
        (J := (d₁ + d₂ + d₃) / 2)
        (P := ((d₂ + d₃ - d₁) / 2).factorial * ((d₁ + d₃ - d₂) / 2).factorial *
          ((d₁ + d₂ - d₃) / 2).factorial * i₁.factorial * (d₁ - i₁).factorial * i₂.factorial *
          (d₂ - i₂).factorial * i₃.factorial * (d₃ - i₃).factorial)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by ring)]
    -- the symmetric sum of the transposed square is shifted by `t = i₁ - L`
    have hS : symmetricRacahSum i₁ ((d₁ + d₃ - d₂) / 2 : ℕ) ((d₃ - i₃ : ℕ) : ℤ) 0
        ((i₁ : ℤ) - ((d₁ + d₂ - d₃) / 2 : ℕ)) ((i₁ : ℤ) - ((d₂ - i₂ : ℕ) : ℤ)) =
        (-1 : ℝ) ^ ((i₁ : ℤ) - ((d₁ + d₂ - d₃) / 2 : ℕ)) *
          symmetricRacahSum ((d₁ + d₂ - d₃) / 2 : ℕ) ((d₁ - i₁ : ℕ) : ℤ) i₂ 0
            (((d₁ + d₂ - d₃) / 2 : ℕ) - i₁) (((d₁ + d₂ - d₃) / 2 : ℕ) - ((d₂ - i₂ : ℕ) : ℤ)) := by
      rw [← symmetricRacahSum_add, symmetricRacahSum_swap_y]
      congr! 1 <;> omega
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (((d₂ + d₃ - d₁) / 2 + i₂ : ℕ) : ℤ) +
        ((i₁ : ℤ) - ((d₁ + d₂ - d₃) / 2 : ℕ)) =
        (((d₂ + d₃ - d₁) / 2 + (d₃ - i₃) : ℕ) : ℤ) + 2 * k :=
      ⟨((((d₂ + d₃ - d₁) / 2 + i₂ : ℕ) : ℤ) + ((i₁ : ℤ) - ((d₁ + d₂ - d₃) / 2 : ℕ)) -
        (((d₂ + d₃ - d₁) / 2 + (d₃ - i₃) : ℕ) : ℤ)) / 2, by omega⟩
    have hsign : (-1 : ℝ) ^ ((d₂ + d₃ - d₁) / 2 + (d₃ - i₃)) =
        (-1) ^ ((d₂ + d₃ - d₁) / 2 + i₂) * (-1) ^ ((i₁ : ℤ) - ((d₁ + d₂ - d₃) / 2 : ℕ)) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num), hk,
        zpow_add₀ (by norm_num), Even.neg_one_zpow ⟨k, two_mul k⟩, mul_one]
    rw [hS, hsign]
    ring
  · exact threeJ_eq_threeJ_of_support_imp (fun h ↦ hs ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
      fun hR ↦ by
        obtain ⟨_, _, _, r, hr⟩ := isTriad_iff.1 hR.1
        obtain ⟨_, _, _, _⟩ := hR.2
        exact ⟨isTriad_iff.2 ⟨by omega, by omega, by omega, Nat.even_iff.2 (by omega)⟩,
          by omega, by omega, by omega, hm⟩

/-- **Regge symmetry, cyclic permutation of the rows and the columns of the Regge square**
(DLMF 34.3.12): for an admissible triple `(j₁, j₂, j₃)` and `m₁ + m₂ + m₃ = 0`,
`(j₁ j₂ j₃; m₁ m₂ m₃)` equals
`(½(j₁+j₂-m₃) ½(j₂+j₃-m₁) ½(j₁+j₃-m₂); j₃-½(j₁+j₂+m₃) j₁-½(j₂+j₃+m₁) j₂-½(j₁+j₃+m₂))`,
without sign. In labels the spins on the right are `(d₁ + d₂ - d₃) / 2 + (d₃ - i₃)`,
`(d₂ + d₃ - d₁) / 2 + (d₁ - i₁)` and `(d₁ + d₃ - d₂) / 2 + (d₂ - i₂)`, with indices `d₃ - i₃`,
`d₁ - i₁` and `d₂ - i₂`. Off the support of the left side both sides are `0`. -/
theorem threeJ_regge_cycle {d₁ d₂ d₃ i₁ i₂ i₃ : ℕ} (h : IsTriad d₁ d₂ d₃)
    (hm : 2 * (i₁ + i₂ + i₃) = d₁ + d₂ + d₃) :
    threeJ d₁ d₂ d₃ i₁ i₂ i₃ =
      threeJ ((d₁ + d₂ - d₃) / 2 + (d₃ - i₃)) ((d₂ + d₃ - d₁) / 2 + (d₁ - i₁))
        ((d₁ + d₃ - d₂) / 2 + (d₂ - i₂)) (d₃ - i₃) (d₁ - i₁) (d₂ - i₂) := by
  obtain ⟨_, _, _, r, hr⟩ := isTriad_iff.1 h
  by_cases hs : i₁ ≤ d₁ ∧ i₂ ≤ d₂ ∧ i₃ ≤ d₃
  · obtain ⟨h₁, h₂, h₃⟩ := hs
    have h' : IsTriad ((d₁ + d₂ - d₃) / 2 + (d₃ - i₃)) ((d₂ + d₃ - d₁) / 2 + (d₁ - i₁))
        ((d₁ + d₃ - d₂) / 2 + (d₂ - i₂)) :=
      isTriad_iff.2 ⟨by omega, by omega, by omega, Nat.even_iff.2 (by omega)⟩
    -- the permuted square has the same nine entries
    rw [threeJ_eq_sqrt_mul_symmetricRacahSum h h₁ h₂ hm rfl rfl rfl rfl rfl rfl rfl rfl,
      threeJ_eq_sqrt_mul_symmetricRacahSum h' (by omega) (by omega) (by omega)
        (i₁ := d₃ - i₃) (i₂ := d₁ - i₁) (i₃ := d₂ - i₂) (a₁ := i₃) (a₂ := i₁) (a₃ := i₂)
        (b₁ := (d₁ + d₂ - d₃) / 2) (b₂ := (d₂ + d₃ - d₁) / 2) (b₃ := (d₁ + d₃ - d₂) / 2)
        (J := (d₁ + d₂ + d₃) / 2)
        (P := ((d₂ + d₃ - d₁) / 2).factorial * ((d₁ + d₃ - d₂) / 2).factorial *
          ((d₁ + d₂ - d₃) / 2).factorial * i₁.factorial * (d₁ - i₁).factorial * i₂.factorial *
          (d₂ - i₂).factorial * i₃.factorial * (d₃ - i₃).factorial)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by ring)]
    have hS : symmetricRacahSum i₂ ((d₁ + d₂ - d₃) / 2 : ℕ) ((d₁ - i₁ : ℕ) : ℤ) 0
        ((i₂ : ℤ) - ((d₃ - i₃ : ℕ) : ℤ)) ((i₂ : ℤ) - ((d₂ + d₃ - d₁) / 2 : ℕ)) =
        symmetricRacahSum ((d₁ + d₂ - d₃) / 2 : ℕ) ((d₁ - i₁ : ℕ) : ℤ) i₂ 0
          (((d₁ + d₂ - d₃) / 2 : ℕ) - i₁) (((d₁ + d₂ - d₃) / 2 : ℕ) - ((d₂ - i₂ : ℕ) : ℤ)) := by
      rw [symmetricRacahSum_cycle_x]
      congr! 1 <;> omega
    rw [hS, neg_one_pow_congr (m := i₃ + (d₁ + d₃ - d₂) / 2)
      (n := (d₂ + d₃ - d₁) / 2 + (d₃ - i₃)) (by rw [Nat.even_iff, Nat.even_iff]; omega)]
  · refine threeJ_eq_threeJ_of_support_imp (fun h' ↦ hs ⟨h'.2.1, h'.2.2.1, h'.2.2.2.1⟩)
      fun hR ↦ ?_
    obtain ⟨_, _, _, r', hr'⟩ := isTriad_iff.1 hR.1
    obtain ⟨_, _, _, _⟩ := hR.2
    exact ⟨h, by omega, by omega, by omega, hm⟩

end TauCeti.SU2
