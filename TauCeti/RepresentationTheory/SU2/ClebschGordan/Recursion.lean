/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.ClebschGordan.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Factorial
import TauCeti.RepresentationTheory.SU2.ClebschGordan.Ladder
import TauCeti.RepresentationTheory.SU2.ClebschGordan.Symmetry

/-!
# Recursion relations for the Clebsch–Gordan coefficients

The Clebsch–Gordan coefficients `(j₁ m₁ j₂ m₂ | j₁ j₂ j m)` (`TauCeti.SU2.clebschGordan`)
satisfy two three-term recursions [Edmonds, (3.5.9)–(3.5.10)]. They say that the lowering and
raising operators `J_∓ = J_∓^{(1)} + J_∓^{(2)}` of the tensor product act on the coupled vector
`w_{jm} = Σ (j₁ m₁ j₂ m₂ | j m) e_{m₁} ⊗ e_{m₂}` as on the standard basis vector `e_m`, which is
how the coupled vectors are seen to transform as the representation of spin `j`. This file proves
both recursions for the coefficients given by Racah's formula, for all indices, together with two
further three-term recursions in the form of DLMF §34.3: the Casimir recursion, which follows from
the first two, and a recursion that lowers both coupled spins by `½`.

In indices `m_r = i_r - d_r / 2`, the matrix entries `√((j ∓ m)(j ± m + 1))` of the raising and
lowering operators are `√((i + 1)(d - i))`, and both recursions are written with the index `i`
shifted by one so that no index goes negative.

## Main results

* `TauCeti.SU2.clebschGordan_lowering`: the lowering recursion [Edmonds, (3.5.9)],
  `√((j + m + 1)(j - m)) (m₁ m₂ | j m) = √((j₁ + m₁ + 1)(j₁ - m₁)) (m₁ + 1, m₂ | j, m + 1)
  + √((j₂ + m₂ + 1)(j₂ - m₂)) (m₁, m₂ + 1 | j, m + 1)`.
* `TauCeti.SU2.clebschGordan_raising`: the raising recursion [Edmonds, (3.5.10)],
  `√((j + m + 1)(j - m)) (m₁ + 1, m₂ + 1 | j, m + 1) = √((j₁ + m₁ + 1)(j₁ - m₁)) (m₁, m₂ + 1 | j m)
  + √((j₂ + m₂ + 1)(j₂ - m₂)) (m₁ + 1, m₂ | j m)`.
* `TauCeti.SU2.clebschGordan_raising_zero_left`, `TauCeti.SU2.clebschGordan_raising_zero_right`:
  the raising recursion at the lowest weight `m₁ = -j₁`, respectively `m₂ = -j₂`, of one of the
  two spins, where only one term remains on the right.
* `TauCeti.SU2.clebschGordan_casimir`: the Casimir recursion (DLMF 34.3.14, in Clebsch–Gordan
  form), `(j(j + 1) - j₁(j₁ + 1) - j₂(j₂ + 1) - 2 m₁ m₂) (m₁ m₂ | j m)` as a combination of
  `(m₁ + 1, m₂ - 1 | j m)` and `(m₁ - 1, m₂ + 1 | j m)`; it is the lowering recursion followed by
  the raising recursion, the coupled vector being an eigenvector of the Casimir operator.
* `TauCeti.SU2.sum_clebschGordan_mul_casimir`: the operator `2 J₁·J₂ = J² - J₁² - J₂²` is
  symmetric and acts on the coefficients of spin `j` by `j(j + 1) - j₁(j₁ + 1) - j₂(j₂ + 1)`.
* `TauCeti.SU2.sqrt_mul_clebschGordan_succ_succ`: the recursion in the spins (DLMF 34.3.13, in
  Clebsch–Gordan form), relating the coefficient with spins `j₁ + ½`, `j₂ + ½` to two with spins
  `j₁`, `j₂` and the same `j m`.
* `TauCeti.SU2.clebschGordan_raising_truncated`, `TauCeti.SU2.clebschGordan_lowering_truncated`:
  the raising and lowering recursions for all indices, with a factor `0` in front of a
  coefficient whose index would be negative.
* `TauCeti.SU2.clebschGordan_raising_top`: raising annihilates the top weight `m = j`.

## Implementation notes

Both recursions are proved by substitution in Racah's sum. Its summand is a product of six
reciprocal factorials, and the sum is rewritten with the reciprocal factorial `1 / Γ(x + 1)`
of a real argument (`Real.invFactorial`), which vanishes at the negative integers. Shifting
a magnetic index by one then shifts the real parameters of the sum by one, the summands whose
factorials would have negative arguments are `0` without case analysis, and the recursions
become the identities `x / Γ(x + 1) = 1 / Γ(x)` for the six factors, together with one shift
`z ↦ z + 1` of the summation index.

At the lowest weight of one spin a single summation index contributes to Racah's sum on both
sides of the raising recursion, so its boundary cases are evaluated directly from that term.

The recursion in the spins lowers the upper limit `L = j₁ + j₂ - j` of Racah's sum by one, and
becomes the identity `(L + 1) S_{L+1} = S_L - S'_L` of two sums over `0 ≤ z ≤ L` with shifted
parameters; at the boundary indices the sum that would belong to an out-of-range coefficient
vanishes for the same reason as the coefficient.

## References

* [Edmonds] A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press,
  1957, §§3.5–3.6. Equation numbers and pages refer to the 1957 printing.
* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §8.2.7.
* NIST Digital Library of Mathematical Functions, §34.3, <https://dlmf.nist.gov/34.3>.

The statements of the lowering and raising recursions follow the prior formalization lean-SFVK of
B. J. Braams (<https://github.com/bjbraams/lean-SFVK>, Apache-2.0), commit `2a512fe`, file
`SFVK/ClebschGordan/Coefficients.lean`, where they are stated without proof. lean-DLMF of
B. J. Braams (<https://github.com/bjbraams/lean-DLMF>, Apache-2.0), commit `b93e6e89`, file
`DLMF/WignerSymbols/ThreeJRecursion.lean`, proves DLMF 34.3.13 and 34.3.14, the spin and Casimir
recursions in 3-j form.
-/

public section

namespace TauCeti.SU2

open Finset
open Real (invFactorial invFactorial_eq_zero_iff invFactorial_natCast
  invFactorial_natCast_sub_of_le invFactorial_natCast_sub_eq_zero_of_lt
  invFactorial_neg_natCast_sub_one invFactorial_sub_one)

/-! ### Racah's sum with real parameters -/

/-- The summand of Racah's sum with real parameters `a`, `b`, `c`, `e`: at the parameters
`a = j₁ - m₁`, `b = j₂ + m₂`, `c = j - j₂ + m₁`, `e = j - j₁ - m₂` and `L = j₁ + j₂ - j`, it is
`(-1)^z / (z! (L - z)! (a - z)! (b - z)! (c + z)! (e + z)!)`. -/
private noncomputable def racahTerm (L : ℕ) (a b c e : ℝ) (z : ℕ) : ℝ :=
  (-1) ^ z * (invFactorial z * invFactorial ((L : ℝ) - z) * invFactorial (a - z) *
    invFactorial (b - z) * invFactorial (c + z) * invFactorial (e + z))

/-- Racah's sum with real parameters, over `0 ≤ z ≤ L`. -/
private noncomputable def racahSum (L : ℕ) (a b c e : ℝ) : ℝ :=
  ∑ z ∈ range (L + 1), racahTerm L a b c e z

/-- Lowering `a` and raising `c` by one in a summand. -/
private theorem sub_mul_racahTerm (L : ℕ) (a b c e : ℝ) (z : ℕ) :
    (a - z) * racahTerm L a b c e z = (c + 1 + z) * racahTerm L (a - 1) b (c + 1) e z := by
  have h₁ : (a - z) * invFactorial (a - z) = invFactorial (a - 1 - z) := by
    rw [← invFactorial_sub_one]; ring_nf
  have h₂ : (c + 1 + z) * invFactorial (c + 1 + z) = invFactorial (c + z) := by
    rw [← invFactorial_sub_one]; ring_nf
  unfold racahTerm
  linear_combination ((-1) ^ z * invFactorial z * invFactorial ((L : ℝ) - z) *
      invFactorial (b - z) * invFactorial (e + z) * invFactorial (c + z)) * h₁ -
    ((-1) ^ z * invFactorial z * invFactorial ((L : ℝ) - z) * invFactorial (b - z) *
      invFactorial (e + z) * invFactorial (a - 1 - z)) * h₂

/-- Lowering `e` and raising `b` by one in a summand. -/
private theorem add_mul_racahTerm (L : ℕ) (a b c e : ℝ) (z : ℕ) :
    (e + z) * racahTerm L a b c e z = (b + 1 - z) * racahTerm L a (b + 1) c (e - 1) z := by
  have h₁ : (e + z) * invFactorial (e + z) = invFactorial (e - 1 + z) := by
    rw [← invFactorial_sub_one]; ring_nf
  have h₂ : (b + 1 - z) * invFactorial (b + 1 - z) = invFactorial (b - z) := by
    rw [← invFactorial_sub_one]; ring_nf
  unfold racahTerm
  linear_combination ((-1) ^ z * invFactorial z * invFactorial ((L : ℝ) - z) *
      invFactorial (a - z) * invFactorial (c + z) * invFactorial (b - z)) * h₁ -
    ((-1) ^ z * invFactorial z * invFactorial ((L : ℝ) - z) * invFactorial (a - z) *
      invFactorial (c + z) * invFactorial (e - 1 + z)) * h₂

/-- The shift `z ↦ z + 1` of the summation index. -/
private theorem sub_mul_racahTerm_eq_succ (L : ℕ) (a b c e : ℝ) (z : ℕ) :
    ((z : ℝ) - L) * racahTerm L a b c e z =
      ((z + 1 : ℕ) : ℝ) * racahTerm L (a + 1) (b + 1) (c - 1) (e - 1) (z + 1) := by
  have h₁ : ((z : ℝ) + 1) * invFactorial ((z : ℝ) + 1) = invFactorial z := by
    rw [← invFactorial_sub_one]; ring_nf
  have h₂ : ((L : ℝ) - z) * invFactorial ((L : ℝ) - z) = invFactorial ((L : ℝ) - z - 1) :=
    (invFactorial_sub_one _).symm
  unfold racahTerm
  push_cast
  rw [show a + 1 - ((z : ℝ) + 1) = a - z by ring, show b + 1 - ((z : ℝ) + 1) = b - z by ring,
    show c - 1 + ((z : ℝ) + 1) = c + z by ring, show e - 1 + ((z : ℝ) + 1) = e + z by ring,
    show (L : ℝ) - ((z : ℝ) + 1) = L - z - 1 by ring]
  linear_combination (-((-1) ^ z * invFactorial (a - z) * invFactorial (b - z) *
      invFactorial (c + z) * invFactorial (e + z) * invFactorial z)) * h₂ +
    ((-1) ^ z * invFactorial (a - z) * invFactorial (b - z) * invFactorial (c + z) *
      invFactorial (e + z) * invFactorial ((L : ℝ) - z - 1)) * h₁

/-- The shift `z ↦ z + 1` of the summation index, summed over `0 ≤ z ≤ L`. -/
private theorem sum_sub_mul_racahTerm (L : ℕ) (a b c e : ℝ) :
    ∑ z ∈ range (L + 1), ((z : ℝ) - L) * racahTerm L a b c e z =
      ∑ z ∈ range (L + 1), (z : ℝ) * racahTerm L (a + 1) (b + 1) (c - 1) (e - 1) z := by
  have h₀ : racahTerm L (a + 1) (b + 1) (c - 1) (e - 1) (L + 1) = 0 := by
    rw [racahTerm, invFactorial_natCast_sub_eq_zero_of_lt L.lt_succ_self]
    simp
  have h := sum_range_succ' (fun z ↦ (z : ℝ) * racahTerm L (a + 1) (b + 1) (c - 1) (e - 1) z)
    (L + 1)
  rw [sum_range_succ, h₀, mul_zero, add_zero, Nat.cast_zero, zero_mul, add_zero] at h
  rw [h]
  exact sum_congr rfl fun z _ ↦ sub_mul_racahTerm_eq_succ L a b c e z

/-- The three-term identity of Racah's sum behind the lowering recursion. -/
private theorem racahSum_lowering (L : ℕ) (a b c e : ℝ) :
    (a + e) * racahSum L a b c e =
      (c + L + 1) * racahSum L (a - 1) b (c + 1) e + (b + 1) * racahSum L a (b + 1) c (e - 1) := by
  have hshift := sum_sub_mul_racahTerm L (a - 1) b (c + 1) e
  rw [sub_add_cancel, add_sub_cancel_right] at hshift
  have key (z : ℕ) : (a + e) * racahTerm L a b c e z =
      (c + L + 1) * racahTerm L (a - 1) b (c + 1) e z +
        (b + 1) * racahTerm L a (b + 1) c (e - 1) z +
        (((z : ℝ) - L) * racahTerm L (a - 1) b (c + 1) e z -
          (z : ℝ) * racahTerm L a (b + 1) c (e - 1) z) := by
    linear_combination sub_mul_racahTerm L a b c e z + add_mul_racahTerm L a b c e z
  simp only [racahSum, mul_sum]
  rw [sum_congr rfl fun z _ ↦ key z, sum_add_distrib, sum_add_distrib, sum_sub_distrib, hshift,
    sub_self, add_zero]

/-- The three-term identity of Racah's sum behind the raising recursion. -/
private theorem racahSum_raising (L : ℕ) (a b c e : ℝ) :
    (b + c) * racahSum L a b c e =
      (a + 1) * racahSum L (a + 1) b (c - 1) e + (e + L + 1) * racahSum L a (b - 1) c (e + 1) := by
  have hshift := sum_sub_mul_racahTerm L a (b - 1) c (e + 1)
  rw [sub_add_cancel, add_sub_cancel_right] at hshift
  have key (z : ℕ) : (b + c) * racahTerm L a b c e z =
      (a + 1) * racahTerm L (a + 1) b (c - 1) e z +
        (e + L + 1) * racahTerm L a (b - 1) c (e + 1) z +
        (((z : ℝ) - L) * racahTerm L a (b - 1) c (e + 1) z -
          (z : ℝ) * racahTerm L (a + 1) b (c - 1) e z) := by
    have h₁ := sub_mul_racahTerm L (a + 1) b (c - 1) e z
    have h₂ := add_mul_racahTerm L a (b - 1) c (e + 1) z
    rw [add_sub_cancel_right, sub_add_cancel] at h₁ h₂
    linear_combination -h₁ - h₂
  simp only [racahSum, mul_sum]
  rw [sum_congr rfl fun z _ ↦ key z, sum_add_distrib, sum_add_distrib, sum_sub_distrib, hshift,
    sub_self, add_zero]

/-- Racah's sum vanishes when each summand has a factorial of a negative integer from `a - z` or
from `e + z`. -/
private theorem racahSum_eq_zero {L : ℕ} {a b c e : ℝ}
    (h : ∀ z ≤ L, (∃ n : ℕ, a - z = -(n + 1)) ∨ ∃ n : ℕ, e + z = -(n + 1)) :
    racahSum L a b c e = 0 :=
  sum_eq_zero fun z hz ↦ by
    rcases h z (Nat.lt_succ_iff.1 (mem_range.1 hz)) with ⟨n, hn⟩ | ⟨n, hn⟩
    · simp [racahTerm, (invFactorial_eq_zero_iff (a - z)).2 ⟨n, by linarith⟩]
    · simp [racahTerm, (invFactorial_eq_zero_iff (e + z)).2 ⟨n, by linarith⟩]

/-! ### Racah's formula through the real sum -/

/-- The summand of Racah's formula is the real summand at the parameters `a = d₁ - i₁`,
`b = i₂`, `c = i₁ - L` and `e = d₂ - i₂ - L`. -/
private theorem clebschGordanTerm_eq_racahTerm {d₁ d₂ d i₁ i₂ z : ℕ} (h₁ : i₁ ≤ d₁)
    (h₂ : i₂ ≤ d₂) (hz : z ≤ (d₁ + d₂ - d) / 2) :
    clebschGordanTerm d₁ d₂ d i₁ i₂ z =
      racahTerm ((d₁ + d₂ - d) / 2) ((d₁ : ℝ) - i₁) i₂ ((i₁ : ℝ) - ((d₁ + d₂ - d) / 2 : ℕ))
        ((d₂ : ℝ) - i₂ - ((d₁ + d₂ - d) / 2 : ℕ)) z := by
  rw [clebschGordanTerm_def, racahTerm]
  generalize (d₁ + d₂ - d) / 2 = L at *
  split_ifs with h
  · obtain ⟨hc, he, ha, hb⟩ := h
    rw [show (d₁ : ℝ) - i₁ - z = ((d₁ - i₁ : ℕ) : ℝ) - z by rw [Nat.cast_sub h₁],
      show (i₁ : ℝ) - L + z = ((z + i₁ : ℕ) : ℝ) - L by push_cast; ring,
      show (d₂ : ℝ) - i₂ - L + z = ((z + (d₂ - i₂) : ℕ) : ℝ) - L by push_cast [h₂]; ring,
      invFactorial_natCast, invFactorial_natCast_sub_of_le hz, invFactorial_natCast_sub_of_le ha,
      invFactorial_natCast_sub_of_le hb, invFactorial_natCast_sub_of_le hc,
      invFactorial_natCast_sub_of_le he]
    push_cast
    simp only [div_eq_mul_inv, mul_inv]
  · simp only [not_and_or, not_le] at h
    rcases h with h | h | h | h
    · rw [show (i₁ : ℝ) - L + z = ((z + i₁ : ℕ) : ℝ) - L by push_cast; ring,
        invFactorial_natCast_sub_eq_zero_of_lt h]
      simp
    · rw [show (d₂ : ℝ) - i₂ - L + z = ((z + (d₂ - i₂) : ℕ) : ℝ) - L by push_cast [h₂]; ring,
        invFactorial_natCast_sub_eq_zero_of_lt h]
      simp
    · rw [show (d₁ : ℝ) - i₁ - z = ((d₁ - i₁ : ℕ) : ℝ) - z by rw [Nat.cast_sub h₁],
        invFactorial_natCast_sub_eq_zero_of_lt h]
      simp
    · rw [invFactorial_natCast_sub_eq_zero_of_lt h]
      simp

/-- On its support, the Clebsch–Gordan coefficient is the square root of
`clebschGordanPrefactor` times Racah's sum at the real parameters `a = d₁ - i₁`, `b = i₂`,
`c = i₁ - L` and `e = d₂ - i₂ - L`. -/
private theorem clebschGordan_eq_sqrt_mul_racahSum {d₁ d₂ d i₁ i₂ i : ℕ} (h : IsTriad d₁ d₂ d)
    (h₁ : i₁ ≤ d₁) (h₂ : i₂ ≤ d₂) (hi : i ≤ d) (hm : 2 * i + d₁ + d₂ = 2 * i₁ + 2 * i₂ + d)
    {a b c e : ℝ} (ha : (d₁ : ℝ) - i₁ = a) (hb : (i₂ : ℝ) = b)
    (hc : (i₁ : ℝ) - ((d₁ + d₂ - d) / 2 : ℕ) = c)
    (he : (d₂ : ℝ) - i₂ - ((d₁ + d₂ - d) / 2 : ℕ) = e) :
    clebschGordan d₁ d₂ d i₁ i₂ i =
      Real.sqrt (clebschGordanPrefactor d₁ d₂ d i₁ i₂ i) *
        racahSum ((d₁ + d₂ - d) / 2) a b c e := by
  subst ha hb hc he
  rw [clebschGordan_of_isTriad h h₁ h₂ hi hm, racahSum]
  exact congrArg _ (sum_congr rfl fun z hz ↦
    clebschGordanTerm_eq_racahTerm h₁ h₂ (Nat.lt_succ_iff.1 (mem_range.1 hz)))

/-! ### The prefactors at neighbouring indices -/

private theorem clebschGordanPrefactor_succ_left {d₁ d₂ d i₁ i₂ i : ℕ} (h₁ : i₁ < d₁)
    (hi : i < d) :
    clebschGordanPrefactor d₁ d₂ d (i₁ + 1) i₂ (i + 1) * (((d₁ - i₁) * (d - i) : ℕ) : ℝ) =
      clebschGordanPrefactor d₁ d₂ d i₁ i₂ i * (((i₁ + 1) * (i + 1) : ℕ) : ℝ) := by
  obtain ⟨n₁, hn₁⟩ : ∃ n, d₁ - i₁ = n + 1 := ⟨d₁ - i₁ - 1, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, d - i = n + 1 := ⟨d - i - 1, by omega⟩
  rw [clebschGordanPrefactor_def, clebschGordanPrefactor_def, show d₁ - (i₁ + 1) = n₁ by omega,
    show d - (i + 1) = n by omega, hn₁, hn]
  simp only [Nat.factorial_succ]
  push_cast
  ring

private theorem clebschGordanPrefactor_succ_right {d₁ d₂ d i₁ i₂ i : ℕ} (h₂ : i₂ < d₂)
    (hi : i < d) :
    clebschGordanPrefactor d₁ d₂ d i₁ (i₂ + 1) (i + 1) * (((d₂ - i₂) * (d - i) : ℕ) : ℝ) =
      clebschGordanPrefactor d₁ d₂ d i₁ i₂ i * (((i₂ + 1) * (i + 1) : ℕ) : ℝ) := by
  obtain ⟨n₂, hn₂⟩ : ∃ n, d₂ - i₂ = n + 1 := ⟨d₂ - i₂ - 1, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, d - i = n + 1 := ⟨d - i - 1, by omega⟩
  rw [clebschGordanPrefactor_def, clebschGordanPrefactor_def, show d₂ - (i₂ + 1) = n₂ by omega,
    show d - (i + 1) = n by omega, hn₂, hn]
  simp only [Nat.factorial_succ]
  push_cast
  ring

private theorem clebschGordanPrefactor_succ_right_eq {d₁ d₂ d i₁ i₂ i : ℕ} (h₁ : i₁ < d₁)
    (h₂ : i₂ < d₂) :
    clebschGordanPrefactor d₁ d₂ d i₁ (i₂ + 1) i * (((i₁ + 1) * (d₂ - i₂) : ℕ) : ℝ) =
      clebschGordanPrefactor d₁ d₂ d (i₁ + 1) i₂ i * (((d₁ - i₁) * (i₂ + 1) : ℕ) : ℝ) := by
  obtain ⟨n₁, hn₁⟩ : ∃ n, d₁ - i₁ = n + 1 := ⟨d₁ - i₁ - 1, by omega⟩
  obtain ⟨n₂, hn₂⟩ : ∃ n, d₂ - i₂ = n + 1 := ⟨d₂ - i₂ - 1, by omega⟩
  rw [clebschGordanPrefactor_def, clebschGordanPrefactor_def, show d₁ - (i₁ + 1) = n₁ by omega,
    show d₂ - (i₂ + 1) = n₂ by omega, hn₁, hn₂]
  simp only [Nat.factorial_succ]
  push_cast
  ring

/-! ### The terms of the recursions through Racah's sum -/

/-- The square-root step shared by the terms of the recursions: `√x √y √P' = n √P` for natural
numbers `x`, `y`, `n` with `x y P' = n² P`. -/
private theorem sqrt_mul_sqrt_mul_sqrt_of_mul_eq {x y n : ℕ} {P P' : ℝ}
    (h : (x : ℝ) * y * P' = (n : ℝ) ^ 2 * P) :
    Real.sqrt x * Real.sqrt y * Real.sqrt P' = n * Real.sqrt P := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (by positivity), h,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

/-- The first term on the right of the lowering recursion, times `√((i + 1)(d - i))`. -/
private theorem sqrt_mul_sqrt_mul_clebschGordan_succ_left {d₁ d₂ d i₁ i₂ i : ℕ}
    (h : IsTriad d₁ d₂ d) (h₁ : i₁ ≤ d₁) (h₂ : i₂ ≤ d₂) (hi : i < d)
    (hm : 2 * i + d₁ + d₂ = 2 * i₁ + 2 * i₂ + d) :
    Real.sqrt (((i + 1) * (d - i) : ℕ) : ℝ) *
        (Real.sqrt (((i₁ + 1) * (d₁ - i₁) : ℕ) : ℝ) *
          clebschGordan d₁ d₂ d (i₁ + 1) i₂ (i + 1)) =
      (((i₁ + 1) * (i + 1) : ℕ) : ℝ) * Real.sqrt (clebschGordanPrefactor d₁ d₂ d i₁ i₂ i) *
        racahSum ((d₁ + d₂ - d) / 2) ((d₁ : ℝ) - i₁ - 1) i₂
          ((i₁ : ℝ) - ((d₁ + d₂ - d) / 2 : ℕ) + 1) ((d₂ : ℝ) - i₂ - ((d₁ + d₂ - d) / 2 : ℕ)) := by
  rcases h₁.lt_or_eq with h₁ | rfl
  · have hP := clebschGordanPrefactor_succ_left (d₂ := d₂) (i₂ := i₂) h₁ hi
    push_cast at hP
    rw [clebschGordan_eq_sqrt_mul_racahSum h h₁ h₂ hi (by omega) (a := (d₁ : ℝ) - i₁ - 1)
      (c := (i₁ : ℝ) - ((d₁ + d₂ - d) / 2 : ℕ) + 1) (by push_cast; ring) rfl (by push_cast; ring)
      rfl, ← mul_assoc, ← mul_assoc]
    congr 1
    exact sqrt_mul_sqrt_mul_sqrt_of_mul_eq (by
      push_cast; linear_combination ((i₁ : ℝ) + 1) * ((i : ℝ) + 1) * hP)
  · rw [racahSum_eq_zero fun z _ ↦ Or.inl ⟨z, by ring⟩]
    simp

/-- The second term on the right of the lowering recursion, times `√((i + 1)(d - i))`. -/
private theorem sqrt_mul_sqrt_mul_clebschGordan_succ_right {d₁ d₂ d i₁ i₂ i : ℕ}
    (h : IsTriad d₁ d₂ d) (h₁ : i₁ ≤ d₁) (h₂ : i₂ ≤ d₂) (hi : i < d)
    (hm : 2 * i + d₁ + d₂ = 2 * i₁ + 2 * i₂ + d) :
    Real.sqrt (((i + 1) * (d - i) : ℕ) : ℝ) *
        (Real.sqrt (((i₂ + 1) * (d₂ - i₂) : ℕ) : ℝ) *
          clebschGordan d₁ d₂ d i₁ (i₂ + 1) (i + 1)) =
      (((i₂ + 1) * (i + 1) : ℕ) : ℝ) * Real.sqrt (clebschGordanPrefactor d₁ d₂ d i₁ i₂ i) *
        racahSum ((d₁ + d₂ - d) / 2) ((d₁ : ℝ) - i₁) ((i₂ : ℝ) + 1)
          ((i₁ : ℝ) - ((d₁ + d₂ - d) / 2 : ℕ)) ((d₂ : ℝ) - i₂ - ((d₁ + d₂ - d) / 2 : ℕ) - 1) := by
  rcases h₂.lt_or_eq with h₂ | rfl
  · have hP := clebschGordanPrefactor_succ_right (d₁ := d₁) (i₁ := i₁) h₂ hi
    push_cast at hP
    rw [clebschGordan_eq_sqrt_mul_racahSum h h₁ h₂ hi (by omega) (b := (i₂ : ℝ) + 1)
      (e := (d₂ : ℝ) - i₂ - ((d₁ + d₂ - d) / 2 : ℕ) - 1) rfl (by push_cast; ring) rfl
      (by push_cast; ring), ← mul_assoc, ← mul_assoc]
    congr 1
    exact sqrt_mul_sqrt_mul_sqrt_of_mul_eq (by
      push_cast; linear_combination ((i₂ : ℝ) + 1) * ((i : ℝ) + 1) * hP)
  · rw [racahSum_eq_zero fun z hz ↦ Or.inr ⟨(d₁ + i₂ - d) / 2 - z, by
      rw [Nat.cast_sub hz]; ring⟩]
    simp

/-- The left side of the raising recursion, times `√((j₂ + m₂ + 1)(j₂ - m₂))`. -/
private theorem sqrt_mul_sqrt_mul_clebschGordan_succ_succ {d₁ d₂ d i₁ i₂ i : ℕ}
    (h : IsTriad d₁ d₂ d) (h₁ : i₁ < d₁) (h₂ : i₂ < d₂) (hi : i ≤ d)
    (hm : 2 * i + d₁ + d₂ = 2 * i₁ + 2 * i₂ + 2 + d) :
    Real.sqrt (((i₂ + 1) * (d₂ - i₂) : ℕ) : ℝ) *
        (Real.sqrt (((i + 1) * (d - i) : ℕ) : ℝ) *
          clebschGordan d₁ d₂ d (i₁ + 1) (i₂ + 1) (i + 1)) =
      (((i₂ + 1) * (i + 1) : ℕ) : ℝ) *
        Real.sqrt (clebschGordanPrefactor d₁ d₂ d (i₁ + 1) i₂ i) *
        racahSum ((d₁ + d₂ - d) / 2) ((d₁ : ℝ) - i₁ - 1) ((i₂ : ℝ) + 1)
          ((i₁ : ℝ) + 1 - ((d₁ + d₂ - d) / 2 : ℕ))
          ((d₂ : ℝ) - i₂ - 1 - ((d₁ + d₂ - d) / 2 : ℕ)) := by
  rcases hi.lt_or_eq with hi | rfl
  · have hP := clebschGordanPrefactor_succ_right (d₁ := d₁) (i₁ := i₁ + 1) h₂ hi
    push_cast at hP
    rw [clebschGordan_eq_sqrt_mul_racahSum h h₁ h₂ hi (by omega) (a := (d₁ : ℝ) - i₁ - 1)
      (b := (i₂ : ℝ) + 1) (c := (i₁ : ℝ) + 1 - ((d₁ + d₂ - d) / 2 : ℕ))
      (e := (d₂ : ℝ) - i₂ - 1 - ((d₁ + d₂ - d) / 2 : ℕ)) (by push_cast; ring) (by push_cast; ring)
      (by push_cast; ring) (by push_cast; ring), ← mul_assoc, ← mul_assoc]
    congr 1
    exact sqrt_mul_sqrt_mul_sqrt_of_mul_eq (by
      push_cast; linear_combination ((i₂ : ℝ) + 1) * ((i : ℝ) + 1) * hP)
  · -- At the top index `i = d` the parameters satisfy `a + e = -1`, so every summand vanishes.
    obtain ⟨hle, -, -, hev⟩ := isTriad_iff.1 h
    rw [Nat.even_iff] at hev
    rw [racahSum_eq_zero fun z _ ↦ ?_]
    · simp
    rcases le_or_gt z (d₁ - i₁ - 1) with hz | hz
    · refine Or.inr ⟨d₁ - i₁ - 1 - z, ?_⟩
      have hn : ((d₂ + z + (d₁ - i₁ - 1 - z) : ℕ) : ℝ) = ((i₂ + (d₁ + d₂ - i) / 2 : ℕ) : ℝ) := by
        congr 1; omega
      push_cast at hn
      linarith
    · refine Or.inl ⟨z - (d₁ - i₁), ?_⟩
      have hn : ((d₁ + (z - (d₁ - i₁)) : ℕ) : ℝ) = ((i₁ + z : ℕ) : ℝ) := by congr 1; omega
      push_cast at hn
      linarith

/-- The first term on the right of the raising recursion, times `√((j₂ + m₂ + 1)(j₂ - m₂))`. -/
private theorem sqrt_mul_sqrt_mul_clebschGordan_succ_right_left {d₁ d₂ d i₁ i₂ i : ℕ}
    (h : IsTriad d₁ d₂ d) (h₁ : i₁ < d₁) (h₂ : i₂ < d₂) (hi : i ≤ d)
    (hm : 2 * i + d₁ + d₂ = 2 * i₁ + 2 * i₂ + 2 + d) :
    Real.sqrt (((i₂ + 1) * (d₂ - i₂) : ℕ) : ℝ) *
        (Real.sqrt (((i₁ + 1) * (d₁ - i₁) : ℕ) : ℝ) * clebschGordan d₁ d₂ d i₁ (i₂ + 1) i) =
      (((d₁ - i₁) * (i₂ + 1) : ℕ) : ℝ) *
        Real.sqrt (clebschGordanPrefactor d₁ d₂ d (i₁ + 1) i₂ i) *
        racahSum ((d₁ + d₂ - d) / 2) ((d₁ : ℝ) - i₁ - 1 + 1) ((i₂ : ℝ) + 1)
          ((i₁ : ℝ) + 1 - ((d₁ + d₂ - d) / 2 : ℕ) - 1)
          ((d₂ : ℝ) - i₂ - 1 - ((d₁ + d₂ - d) / 2 : ℕ)) := by
  have hP := clebschGordanPrefactor_succ_right_eq (d := d) (i := i) h₁ h₂
  push_cast at hP
  rw [clebschGordan_eq_sqrt_mul_racahSum h h₁.le h₂ hi (by omega) (a := (d₁ : ℝ) - i₁ - 1 + 1)
      (b := (i₂ : ℝ) + 1) (c := (i₁ : ℝ) + 1 - ((d₁ + d₂ - d) / 2 : ℕ) - 1)
      (e := (d₂ : ℝ) - i₂ - 1 - ((d₁ + d₂ - d) / 2 : ℕ)) (by ring) (by push_cast; ring)
      (by ring) (by push_cast; ring), ← mul_assoc, ← mul_assoc]
  congr 1
  exact sqrt_mul_sqrt_mul_sqrt_of_mul_eq (by
    push_cast; linear_combination ((d₁ - i₁ : ℕ) : ℝ) * ((i₂ : ℝ) + 1) * hP)

/-! ### The recursions -/

/-- **The lowering recursion** [Edmonds, (3.5.9)], with `m` shifted by one:
`√((j + m + 1)(j - m)) (j₁ m₁ j₂ m₂ | j m) = √((j₁ + m₁ + 1)(j₁ - m₁)) (j₁ m₁ + 1 j₂ m₂ | j m + 1)
+ √((j₂ + m₂ + 1)(j₂ - m₂)) (j₁ m₁ j₂ m₂ + 1 | j m + 1)`, for all indices. -/
theorem clebschGordan_lowering (d₁ d₂ d i₁ i₂ i : ℕ) :
    Real.sqrt (((i + 1) * (d - i) : ℕ) : ℝ) * clebschGordan d₁ d₂ d i₁ i₂ i =
      Real.sqrt (((i₁ + 1) * (d₁ - i₁) : ℕ) : ℝ) * clebschGordan d₁ d₂ d (i₁ + 1) i₂ (i + 1) +
        Real.sqrt (((i₂ + 1) * (d₂ - i₂) : ℕ) : ℝ) *
          clebschGordan d₁ d₂ d i₁ (i₂ + 1) (i + 1) := by
  by_cases hs : IsTriad d₁ d₂ d ∧ i₁ ≤ d₁ ∧ i₂ ≤ d₂ ∧ i < d ∧
      2 * i + d₁ + d₂ = 2 * i₁ + 2 * i₂ + d
  · obtain ⟨h, h₁, h₂, hi, hm⟩ := hs
    refine mul_left_cancel₀ (sqrt_succ_mul_sub_pos hi).ne' ?_
    rw [mul_add, sqrt_mul_sqrt_mul_clebschGordan_succ_left h h₁ h₂ hi hm,
      sqrt_mul_sqrt_mul_clebschGordan_succ_right h h₁ h₂ hi hm, ← mul_assoc,
      Real.mul_self_sqrt (Nat.cast_nonneg _),
      clebschGordan_eq_sqrt_mul_racahSum h h₁ h₂ hi.le hm rfl rfl rfl rfl]
    obtain ⟨hle, -, -, hev⟩ := isTriad_iff.1 h
    rw [Nat.even_iff] at hev
    have hd : (d : ℝ) + 2 * ((d₁ + d₂ - d) / 2 : ℕ) = d₁ + d₂ := by
      exact_mod_cast (by omega : d + 2 * ((d₁ + d₂ - d) / 2) = d₁ + d₂)
    have hi' : (i : ℝ) + ((d₁ + d₂ - d) / 2 : ℕ) = i₁ + i₂ := by
      exact_mod_cast (by omega : i + (d₁ + d₂ - d) / 2 = i₁ + i₂)
    push_cast [Nat.cast_sub hi.le]
    linear_combination ((i : ℝ) + 1) * Real.sqrt (clebschGordanPrefactor d₁ d₂ d i₁ i₂ i) *
        racahSum_lowering ((d₁ + d₂ - d) / 2) ((d₁ : ℝ) - i₁) i₂
          ((i₁ : ℝ) - ((d₁ + d₂ - d) / 2 : ℕ)) ((d₂ : ℝ) - i₂ - ((d₁ + d₂ - d) / 2 : ℕ)) +
      (((i : ℝ) + 1) * Real.sqrt (clebschGordanPrefactor d₁ d₂ d i₁ i₂ i) *
        racahSum ((d₁ + d₂ - d) / 2) ((d₁ : ℝ) - i₁) i₂ ((i₁ : ℝ) - ((d₁ + d₂ - d) / 2 : ℕ))
          ((d₂ : ℝ) - i₂ - ((d₁ + d₂ - d) / 2 : ℕ))) * (hd - hi')
  · simp only [not_and_or, not_le, not_lt] at hs
    rcases hs with h | h | h | h | h
    · simp [clebschGordan_eq_zero_of_not_isTriad h]
    · simp [clebschGordan_eq_zero_of_lt_left h,
        clebschGordan_eq_zero_of_lt_left (h.trans (Nat.lt_succ_self i₁))]
    · simp [clebschGordan_eq_zero_of_lt_right h,
        clebschGordan_eq_zero_of_lt_right (h.trans (Nat.lt_succ_self i₂))]
    · simp [Nat.sub_eq_zero_of_le h, clebschGordan_eq_zero_of_lt (Nat.lt_succ_of_le h)]
    · simp [clebschGordan_eq_zero_of_ne h, clebschGordan_eq_zero_of_ne (show
        2 * (i + 1) + d₁ + d₂ ≠ 2 * (i₁ + 1) + 2 * i₂ + d by omega),
        clebschGordan_eq_zero_of_ne (show 2 * (i + 1) + d₁ + d₂ ≠ 2 * i₁ + 2 * (i₂ + 1) + d by
          omega)]

/-- **The raising recursion** [Edmonds, (3.5.10)], with `m` shifted by one:
`√((j + m + 1)(j - m)) (j₁ m₁ + 1 j₂ m₂ + 1 | j m + 1) = √((j₁ + m₁ + 1)(j₁ - m₁))
(j₁ m₁ j₂ m₂ + 1 | j m) + √((j₂ + m₂ + 1)(j₂ - m₂)) (j₁ m₁ + 1 j₂ m₂ | j m)`, for all indices. -/
theorem clebschGordan_raising (d₁ d₂ d i₁ i₂ i : ℕ) :
    Real.sqrt (((i + 1) * (d - i) : ℕ) : ℝ) * clebschGordan d₁ d₂ d (i₁ + 1) (i₂ + 1) (i + 1) =
      Real.sqrt (((i₁ + 1) * (d₁ - i₁) : ℕ) : ℝ) * clebschGordan d₁ d₂ d i₁ (i₂ + 1) i +
        Real.sqrt (((i₂ + 1) * (d₂ - i₂) : ℕ) : ℝ) * clebschGordan d₁ d₂ d (i₁ + 1) i₂ i := by
  by_cases hs : IsTriad d₁ d₂ d ∧ i₁ < d₁ ∧ i₂ < d₂ ∧ i ≤ d ∧
      2 * i + d₁ + d₂ = 2 * i₁ + 2 * i₂ + 2 + d
  · obtain ⟨h, h₁, h₂, hi, hm⟩ := hs
    refine mul_left_cancel₀ (sqrt_succ_mul_sub_pos h₂).ne' ?_
    rw [mul_add, sqrt_mul_sqrt_mul_clebschGordan_succ_succ h h₁ h₂ hi hm,
      sqrt_mul_sqrt_mul_clebschGordan_succ_right_left h h₁ h₂ hi hm, ← mul_assoc,
      Real.mul_self_sqrt (Nat.cast_nonneg _),
      clebschGordan_eq_sqrt_mul_racahSum h h₁ h₂.le hi (by omega) (a := (d₁ : ℝ) - i₁ - 1)
        (b := (i₂ : ℝ) + 1 - 1) (c := (i₁ : ℝ) + 1 - ((d₁ + d₂ - d) / 2 : ℕ))
        (e := (d₂ : ℝ) - i₂ - 1 - ((d₁ + d₂ - d) / 2 : ℕ) + 1) (by push_cast; ring) (by ring)
        (by push_cast; ring) (by ring)]
    obtain ⟨hle, -, -, hev⟩ := isTriad_iff.1 h
    rw [Nat.even_iff] at hev
    have hi' : (i : ℝ) + ((d₁ + d₂ - d) / 2 : ℕ) = i₁ + i₂ + 1 := by
      exact_mod_cast (by omega : i + (d₁ + d₂ - d) / 2 = i₁ + i₂ + 1)
    push_cast [Nat.cast_sub h₁.le, Nat.cast_sub h₂.le]
    linear_combination ((i₂ : ℝ) + 1) *
        Real.sqrt (clebschGordanPrefactor d₁ d₂ d (i₁ + 1) i₂ i) *
        racahSum_raising ((d₁ + d₂ - d) / 2) ((d₁ : ℝ) - i₁ - 1) ((i₂ : ℝ) + 1)
          ((i₁ : ℝ) + 1 - ((d₁ + d₂ - d) / 2 : ℕ)) ((d₂ : ℝ) - i₂ - 1 - ((d₁ + d₂ - d) / 2 : ℕ)) +
      (((i₂ : ℝ) + 1) * Real.sqrt (clebschGordanPrefactor d₁ d₂ d (i₁ + 1) i₂ i) *
        racahSum ((d₁ + d₂ - d) / 2) ((d₁ : ℝ) - i₁ - 1) ((i₂ : ℝ) + 1)
          ((i₁ : ℝ) + 1 - ((d₁ + d₂ - d) / 2 : ℕ))
          ((d₂ : ℝ) - i₂ - 1 - ((d₁ + d₂ - d) / 2 : ℕ))) * hi'
  · simp only [not_and_or, not_le, not_lt] at hs
    rcases hs with h | h | h | h | h
    · simp [clebschGordan_eq_zero_of_not_isTriad h]
    · simp [Nat.sub_eq_zero_of_le h, clebschGordan_eq_zero_of_lt_left (Nat.lt_succ_of_le h)]
    · simp [Nat.sub_eq_zero_of_le h, clebschGordan_eq_zero_of_lt_right (Nat.lt_succ_of_le h)]
    · simp [clebschGordan_eq_zero_of_lt h,
        clebschGordan_eq_zero_of_lt (h.trans (Nat.lt_succ_self i))]
    · simp [clebschGordan_eq_zero_of_ne (show
        2 * (i + 1) + d₁ + d₂ ≠ 2 * (i₁ + 1) + 2 * (i₂ + 1) + d by omega),
        clebschGordan_eq_zero_of_ne (show 2 * i + d₁ + d₂ ≠ 2 * i₁ + 2 * (i₂ + 1) + d by omega),
        clebschGordan_eq_zero_of_ne (show 2 * i + d₁ + d₂ ≠ 2 * (i₁ + 1) + 2 * i₂ + d by omega)]

/-! ### The raising recursion at the lowest weight of one spin -/

/-- `√x (√P' (s / N')) = √y (√P (s / N))` for natural numbers `x`, `y` and positive `N`, `N'`,
where `P` and `P'` are factors under the square root in Racah's formula, with
`x P' N² = y P N'²`. -/
private theorem sqrt_mul_sqrt_mul_div_eq {x y N N' d₁ d₂ d i₁ i₂ i i₁' i₂' i' : ℕ} {s : ℝ}
    (hN : 0 < N) (hN' : 0 < N')
    (h : (x : ℝ) * clebschGordanPrefactor d₁ d₂ d i₁' i₂' i' * (N : ℝ) ^ 2 =
      y * clebschGordanPrefactor d₁ d₂ d i₁ i₂ i * (N' : ℝ) ^ 2) :
    Real.sqrt x * (Real.sqrt (clebschGordanPrefactor d₁ d₂ d i₁' i₂' i') * (s / N')) =
      Real.sqrt y * (Real.sqrt (clebschGordanPrefactor d₁ d₂ d i₁ i₂ i) * (s / N)) := by
  have hP := (clebschGordanPrefactor_pos d₁ d₂ d i₁ i₂ i).le
  have hP' := (clebschGordanPrefactor_pos d₁ d₂ d i₁' i₂' i').le
  have key : Real.sqrt x * Real.sqrt (clebschGordanPrefactor d₁ d₂ d i₁' i₂' i') * N =
      Real.sqrt y * Real.sqrt (clebschGordanPrefactor d₁ d₂ d i₁ i₂ i) * N' := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (Nat.cast_nonneg _),
      ← Real.sqrt_sq (Nat.cast_nonneg N), ← Real.sqrt_sq (Nat.cast_nonneg N'),
      ← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) hP'),
      ← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) hP), h]
  field_simp
  linear_combination s * key

/-- The case analysis shared by the raising recursions at the lowest weight of one spin: an
identity `√((j + m + 1)(j - m)) C' = √((k + 1)(e - k)) C` between a coefficient `C'` of weight
`m + 1` and a coefficient `C` of weight `m` holds for all indices once it holds for an admissible
triple, equal weights and `k < e`, provided `C'` vanishes when `e ≤ k`. -/
private theorem sqrt_mul_clebschGordan_eq_of_isTriad {d₁ d₂ d i₁ i₂ i₁' i₂' i k e : ℕ}
    (hw : i₁' + i₂' = i₁ + i₂ + 1) (hout : e ≤ k → clebschGordan d₁ d₂ d i₁' i₂' (i + 1) = 0)
    (H : IsTriad d₁ d₂ d → 2 * i + d₁ + d₂ = 2 * i₁ + 2 * i₂ + d → k < e →
      Real.sqrt (((i + 1) * (d - i) : ℕ) : ℝ) * clebschGordan d₁ d₂ d i₁' i₂' (i + 1) =
        Real.sqrt (((k + 1) * (e - k) : ℕ) : ℝ) * clebschGordan d₁ d₂ d i₁ i₂ i) :
    Real.sqrt (((i + 1) * (d - i) : ℕ) : ℝ) * clebschGordan d₁ d₂ d i₁' i₂' (i + 1) =
      Real.sqrt (((k + 1) * (e - k) : ℕ) : ℝ) * clebschGordan d₁ d₂ d i₁ i₂ i := by
  by_cases h : IsTriad d₁ d₂ d
  · by_cases hm : 2 * i + d₁ + d₂ = 2 * i₁ + 2 * i₂ + d
    · rcases lt_or_ge k e with hk | hk
      · exact H h hm hk
      · simp [Nat.sub_eq_zero_of_le hk, hout hk]
    · rw [clebschGordan_eq_zero_of_ne (by omega), clebschGordan_eq_zero_of_ne hm, mul_zero,
        mul_zero]
  · simp [clebschGordan_eq_zero_of_not_isTriad h]

/-- **The raising recursion at `m₁ = -j₁`** [Edmonds, (3.5.10)]: at the lowest weight of the first
spin the term with first magnetic quantum number `-j₁ - 1` is absent from the raising recursion,
and `√((j + m + 1)(j - m)) (-j₁, m₂ + 1 | j, m + 1) = √((j₂ + m₂ + 1)(j₂ - m₂)) (-j₁, m₂ | j m)`,
for all indices. -/
theorem clebschGordan_raising_zero_left (d₁ d₂ d i₂ i : ℕ) :
    Real.sqrt (((i + 1) * (d - i) : ℕ) : ℝ) * clebschGordan d₁ d₂ d 0 (i₂ + 1) (i + 1) =
      Real.sqrt (((i₂ + 1) * (d₂ - i₂) : ℕ) : ℝ) * clebschGordan d₁ d₂ d 0 i₂ i := by
  refine sqrt_mul_clebschGordan_eq_of_isTriad (by omega)
    (fun h₂ ↦ clebschGordan_eq_zero_of_lt_right (Nat.lt_succ_of_le h₂) _ _) fun h hm h₂ ↦ ?_
  obtain ⟨hle, -, h₂', hev⟩ := isTriad_iff.1 h
  rw [Nat.even_iff] at hev
  -- Only the summation index `z = j₁ + j₂ - j` contributes to Racah's sum on either side.
  obtain ⟨n₂, hn₂⟩ : ∃ n, d₂ - i₂ = n + 1 := ⟨d₂ - i₂ - 1, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, d - i = n + 1 := ⟨d - i - 1, by omega⟩
  rw [clebschGordan_eq_sqrt_mul_clebschGordanTerm h (Nat.zero_le _) h₂ (by omega) (by omega)
      (z₀ := (d₁ + d₂ - d) / 2) le_rfl fun z _ _ ↦ clebschGordanTerm_eq_zero (by omega),
    clebschGordan_eq_sqrt_mul_clebschGordanTerm h (Nat.zero_le _) h₂.le (by omega) (by omega)
      (z₀ := (d₁ + d₂ - d) / 2) le_rfl fun z _ _ ↦ clebschGordanTerm_eq_zero (by omega),
    clebschGordanTerm_eq (a := 0) (b := d₁ - (d₁ + d₂ - d) / 2) (c := i + 1) (e := 0)
      (f := n₂) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    clebschGordanTerm_eq (a := 0) (b := d₁ - (d₁ + d₂ - d) / 2) (c := i) (e := 0)
      (f := n₂ + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  refine sqrt_mul_sqrt_mul_div_eq (by positivity) (by positivity) ?_
  rw [clebschGordanPrefactor_def, clebschGordanPrefactor_def, hn₂, hn,
    show d₂ - (i₂ + 1) = n₂ by omega, show d - (i + 1) = n by omega]
  simp only [Nat.factorial_succ]
  push_cast
  ring

/-- **The raising recursion at `m₂ = -j₂`** [Edmonds, (3.5.10)]: at the lowest weight of the second
spin the term with second magnetic quantum number `-j₂ - 1` is absent from the raising recursion,
and `√((j + m + 1)(j - m)) (m₁ + 1, -j₂ | j, m + 1) = √((j₁ + m₁ + 1)(j₁ - m₁)) (m₁, -j₂ | j m)`,
for all indices. -/
theorem clebschGordan_raising_zero_right (d₁ d₂ d i₁ i : ℕ) :
    Real.sqrt (((i + 1) * (d - i) : ℕ) : ℝ) * clebschGordan d₁ d₂ d (i₁ + 1) 0 (i + 1) =
      Real.sqrt (((i₁ + 1) * (d₁ - i₁) : ℕ) : ℝ) * clebschGordan d₁ d₂ d i₁ 0 i := by
  refine sqrt_mul_clebschGordan_eq_of_isTriad (by omega)
    (fun h₁ ↦ clebschGordan_eq_zero_of_lt_left (Nat.lt_succ_of_le h₁) _ _) fun h hm h₁ ↦ ?_
  obtain ⟨hle, h₁', -, hev⟩ := isTriad_iff.1 h
  rw [Nat.even_iff] at hev
  -- Only the summation index `z = 0` contributes to Racah's sum on either side.
  obtain ⟨n₁, hn₁⟩ : ∃ n, d₁ - i₁ = n + 1 := ⟨d₁ - i₁ - 1, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, d - i = n + 1 := ⟨d - i - 1, by omega⟩
  rw [clebschGordan_eq_sqrt_mul_clebschGordanTerm h h₁ (Nat.zero_le _) (by omega) (by omega)
      (z₀ := 0) (Nat.zero_le _) fun z _ _ ↦ clebschGordanTerm_eq_zero (by omega),
    clebschGordan_eq_sqrt_mul_clebschGordanTerm h h₁.le (Nat.zero_le _) (by omega) (by omega)
      (z₀ := 0) (Nat.zero_le _) fun z _ _ ↦ clebschGordanTerm_eq_zero (by omega),
    clebschGordanTerm_eq (a := (d₁ + d₂ - d) / 2) (b := n₁) (c := 0) (e := i + 1)
      (f := d₂ - (d₁ + d₂ - d) / 2) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega),
    clebschGordanTerm_eq (a := (d₁ + d₂ - d) / 2) (b := n₁ + 1) (c := 0) (e := i)
      (f := d₂ - (d₁ + d₂ - d) / 2) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)]
  refine sqrt_mul_sqrt_mul_div_eq (by positivity) (by positivity) ?_
  rw [clebschGordanPrefactor_def, clebschGordanPrefactor_def, hn₁, hn,
    show d₁ - (i₁ + 1) = n₁ by omega, show d - (i + 1) = n by omega]
  simp only [Nat.factorial_succ]
  push_cast
  ring

/-- The raising recursion [Edmonds, (3.5.10)] with the indices of the product basis lowered, for
all indices: a factor `0` stands in front of a coefficient whose index `p - 1` or `q - 1` would be
negative. -/
theorem clebschGordan_raising_truncated (d₁ d₂ d p q i : ℕ) :
    Real.sqrt (((i + 1) * (d - i) : ℕ) : ℝ) * clebschGordan d₁ d₂ d p q (i + 1) =
      Real.sqrt ((p * (d₁ + 1 - p) : ℕ) : ℝ) * clebschGordan d₁ d₂ d (p - 1) q i +
        Real.sqrt ((q * (d₂ + 1 - q) : ℕ) : ℝ) * clebschGordan d₁ d₂ d p (q - 1) i := by
  rcases p with _ | p <;> rcases q with _ | q
  · by_cases h : IsTriad d₁ d₂ d
    · rw [clebschGordan_eq_zero_of_ne (by have := h.le_add; omega)]
      simp
    · simp [clebschGordan_eq_zero_of_not_isTriad h]
  · simpa [Nat.add_sub_add_right] using clebschGordan_raising_zero_left d₁ d₂ d q i
  · simpa [Nat.add_sub_add_right] using clebschGordan_raising_zero_right d₁ d₂ d p i
  · simpa [Nat.add_sub_add_right] using clebschGordan_raising d₁ d₂ d p q i

/-! ### The Casimir recursion -/

/-- The Casimir recursion with the coefficient `(j + m + 1)(j - m) - (j₁ + m₁ + 1)(j₁ - m₁)
- (j₂ + m₂ + 1)(j₂ - m₂)` in natural-number form, for all indices: it is `J₋` followed by `J₊`
applied to the coupled vector. -/
private theorem casimir_natCoeff_mul_clebschGordan (d₁ d₂ d i₁ i₂ i : ℕ) :
    ((((i + 1) * (d - i) : ℕ) : ℝ) - (((i₁ + 1) * (d₁ - i₁) : ℕ) : ℝ) -
        (((i₂ + 1) * (d₂ - i₂) : ℕ) : ℝ)) * clebschGordan d₁ d₂ d i₁ i₂ i =
      Real.sqrt (((d₁ - i₁) * (i₁ + 1) * (d₂ + 1 - i₂) * i₂ : ℕ) : ℝ) *
          clebschGordan d₁ d₂ d (i₁ + 1) (i₂ - 1) i +
        Real.sqrt (((d₁ + 1 - i₁) * i₁ * (d₂ - i₂) * (i₂ + 1) : ℕ) : ℝ) *
          clebschGordan d₁ d₂ d (i₁ - 1) (i₂ + 1) i := by
  have hL := congrArg (Real.sqrt (((i + 1) * (d - i) : ℕ) : ℝ) * ·)
    (clebschGordan_lowering d₁ d₂ d i₁ i₂ i)
  simp only [mul_add, mul_left_comm (Real.sqrt (((i + 1) * (d - i) : ℕ) : ℝ)),
    clebschGordan_raising_truncated, Nat.add_sub_cancel, Nat.add_sub_add_right, ← mul_assoc,
    Real.mul_self_sqrt (Nat.cast_nonneg _)] at hL
  have hs₁ : Real.sqrt (((d₁ - i₁) * (i₁ + 1) * (d₂ + 1 - i₂) * i₂ : ℕ) : ℝ) =
      Real.sqrt (((i₁ + 1) * (d₁ - i₁) : ℕ) : ℝ) * Real.sqrt ((i₂ * (d₂ + 1 - i₂) : ℕ) : ℝ) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul]
    congr 2
    ring
  have hs₂ : Real.sqrt (((d₁ + 1 - i₁) * i₁ * (d₂ - i₂) * (i₂ + 1) : ℕ) : ℝ) =
      Real.sqrt (((i₂ + 1) * (d₂ - i₂) : ℕ) : ℝ) * Real.sqrt ((i₁ * (d₁ + 1 - i₁) : ℕ) : ℝ) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul]
    congr 2
    ring
  rw [hs₁, hs₂]
  linear_combination hL

/-- **The Casimir recursion** (DLMF 34.3.14, in Clebsch–Gordan form), the coefficient form of
`J² w_{jm} = j(j + 1) w_{jm}` for the Casimir operator
`J² = J₁² + J₂² + 2 J₁_z J₂_z + J₁₊ J₂₋ + J₁₋ J₂₊`:
`(j(j + 1) - j₁(j₁ + 1) - j₂(j₂ + 1) - 2 m₁ m₂) (j₁ m₁ j₂ m₂ | j m)` equals
`√((j₁ - m₁)(j₁ + m₁ + 1)(j₂ - m₂ + 1)(j₂ + m₂)) (j₁ m₁ + 1 j₂ m₂ - 1 | j m)
+ √((j₁ - m₁ + 1)(j₁ + m₁)(j₂ - m₂)(j₂ + m₂ + 1)) (j₁ m₁ - 1 j₂ m₂ + 1 | j m)`,
for all indices; a coefficient with an index out of range is `0`, and so is the factor in front
of it whenever the truncated subtraction `i₁ - 1` or `i₂ - 1` would leave the range. -/
theorem clebschGordan_casimir (d₁ d₂ d i₁ i₂ i : ℕ) :
    ((d : ℝ) / 2 * ((d : ℝ) / 2 + 1) - (d₁ : ℝ) / 2 * ((d₁ : ℝ) / 2 + 1) -
        (d₂ : ℝ) / 2 * ((d₂ : ℝ) / 2 + 1) - 2 * ((i₁ : ℝ) - d₁ / 2) * ((i₂ : ℝ) - d₂ / 2)) *
        clebschGordan d₁ d₂ d i₁ i₂ i =
      Real.sqrt (((d₁ - i₁) * (i₁ + 1) * (d₂ + 1 - i₂) * i₂ : ℕ) : ℝ) *
          clebschGordan d₁ d₂ d (i₁ + 1) (i₂ - 1) i +
        Real.sqrt (((d₁ + 1 - i₁) * i₁ * (d₂ - i₂) * (i₂ + 1) : ℕ) : ℝ) *
          clebschGordan d₁ d₂ d (i₁ - 1) (i₂ + 1) i := by
  rw [← casimir_natCoeff_mul_clebschGordan]
  by_cases hs : IsTriad d₁ d₂ d ∧ i₁ ≤ d₁ ∧ i₂ ≤ d₂ ∧ i ≤ d ∧
      2 * i + d₁ + d₂ = 2 * i₁ + 2 * i₂ + d
  · -- On the support, `m = m₁ + m₂` turns the natural-number coefficient into the Casimir one.
    obtain ⟨-, h₁, h₂, hi, hm⟩ := hs
    have hm' : (2 * i + d₁ + d₂ : ℝ) = 2 * i₁ + 2 * i₂ + d := by exact_mod_cast hm
    congr 1
    push_cast [Nat.cast_sub h₁, Nat.cast_sub h₂, Nat.cast_sub hi]
    linear_combination ((1 : ℝ) / 4 * (2 * i - d + 2 * i₁ - d₁ + 2 * i₂ - d₂ + 2)) * hm'
  · rw [clebschGordan_eq_zero_of_notMem_support hs, mul_zero, mul_zero]

/-- The operator `2 J₁·J₂ = J² - J₁² - J₂²` on the box `[0, b] × [0, c]`, summed against the
coefficients of spin `f / 2`, acts on any `G` as the eigenvalue
`f/2 (f/2 + 1) - b/2 (b/2 + 1) - c/2 (c/2 + 1)`. -/
theorem sum_clebschGordan_mul_casimir (b c f l : ℕ) (G : ℕ → ℕ → ℝ) :
    ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1), clebschGordan b c f q r l *
        (2 * ((q : ℝ) - b / 2) * ((r : ℝ) - c / 2) * G q r +
          Real.sqrt (((b - q) * (q + 1) * (c + 1 - r) * r : ℕ) : ℝ) * G (q + 1) (r - 1) +
          Real.sqrt (((b + 1 - q) * q * (c - r) * (r + 1) : ℕ) : ℝ) * G (q - 1) (r + 1)) =
      ((f : ℝ) / 2 * ((f : ℝ) / 2 + 1) - (b : ℝ) / 2 * ((b : ℝ) / 2 + 1) -
          (c : ℝ) / 2 * ((c : ℝ) / 2 + 1)) *
        ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1), clebschGordan b c f q r l * G q r := by
  have h₁ := sum_mul_sqrt_mul_succ_pred b c (fun q r ↦ clebschGordan b c f q r l) G
  have h₂ := sum_mul_sqrt_mul_succ_pred b c G (fun q r ↦ clebschGordan b c f q r l)
  calc _ = ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1),
          clebschGordan b c f q r l * (2 * ((q : ℝ) - b / 2) * ((r : ℝ) - c / 2) * G q r) +
        ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1), clebschGordan b c f q r l *
          (Real.sqrt (((b - q) * (q + 1) * (c + 1 - r) * r : ℕ) : ℝ) * G (q + 1) (r - 1)) +
        ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1),
          Real.sqrt (((b + 1 - q) * q * (c - r) * (r + 1) : ℕ) : ℝ) * G (q - 1) (r + 1) *
            clebschGordan b c f q r l := by
        simp only [← sum_add_distrib]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by
        rw [h₁, ← h₂]
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun q _ ↦ sum_congr rfl fun r _ ↦ by
          linear_combination (-G q r) * clebschGordan_casimir b c f q r l

/-! ### The recursion in the spins -/

/-- Lowering the upper limit `L` of Racah's sum by one in a summand. -/
private theorem succ_sub_mul_racahTerm (L : ℕ) (a b c e : ℝ) (z : ℕ) :
    (((L + 1 : ℕ) : ℝ) - z) * racahTerm (L + 1) a b c e z = racahTerm L a b c e z := by
  have h : (((L + 1 : ℕ) : ℝ) - z) * invFactorial (((L + 1 : ℕ) : ℝ) - z) =
      invFactorial ((L : ℝ) - z) := by
    rw [← invFactorial_sub_one]; push_cast; ring_nf
  unfold racahTerm
  linear_combination ((-1) ^ z * invFactorial z * invFactorial (a - z) * invFactorial (b - z) *
      invFactorial (c + z) * invFactorial (e + z)) * h

/-- The shift `z ↦ z + 1` of the summation index together with `L ↦ L + 1`. -/
private theorem succ_mul_racahTerm_succ (L : ℕ) (a b c e : ℝ) (z : ℕ) :
    ((z + 1 : ℕ) : ℝ) * racahTerm (L + 1) a b c e (z + 1) =
      -racahTerm L (a - 1) (b - 1) (c + 1) (e + 1) z := by
  have h : ((z : ℝ) + 1) * invFactorial ((z : ℝ) + 1) = invFactorial z := by
    rw [← invFactorial_sub_one]; ring_nf
  unfold racahTerm
  push_cast
  rw [show (L : ℝ) + 1 - ((z : ℝ) + 1) = L - z by ring,
    show a - ((z : ℝ) + 1) = a - 1 - z by ring, show b - ((z : ℝ) + 1) = b - 1 - z by ring,
    show c + ((z : ℝ) + 1) = c + 1 + z by ring, show e + ((z : ℝ) + 1) = e + 1 + z by ring,
    pow_succ]
  linear_combination (-((-1) ^ z * invFactorial ((L : ℝ) - z) * invFactorial (a - 1 - z) *
      invFactorial (b - 1 - z) * invFactorial (c + 1 + z) * invFactorial (e + 1 + z))) * h

/-- The three-term identity of Racah's sum behind the recursion in the spins:
`(L + 1) S_{L + 1}(a, b, c, e) = S_L(a, b, c, e) - S_L(a - 1, b - 1, c + 1, e + 1)`. -/
private theorem racahSum_succ (L : ℕ) (a b c e : ℝ) :
    ((L + 1 : ℕ) : ℝ) * racahSum (L + 1) a b c e =
      racahSum L a b c e - racahSum L (a - 1) (b - 1) (c + 1) (e + 1) := by
  have h₁ : ∑ z ∈ range (L + 1 + 1), (((L + 1 : ℕ) : ℝ) - z) * racahTerm (L + 1) a b c e z =
      racahSum L a b c e := by
    rw [sum_range_succ, sub_self, zero_mul, add_zero, racahSum]
    exact sum_congr rfl fun z _ ↦ succ_sub_mul_racahTerm L a b c e z
  have h₂ : ∑ z ∈ range (L + 1 + 1), (z : ℝ) * racahTerm (L + 1) a b c e z =
      -racahSum L (a - 1) (b - 1) (c + 1) (e + 1) := by
    rw [sum_range_succ', Nat.cast_zero, zero_mul, add_zero, racahSum, ← sum_neg_distrib]
    exact sum_congr rfl fun z _ ↦ succ_mul_racahTerm_succ L a b c e z
  rw [racahSum, mul_sum, ← h₁, sub_eq_add_neg, ← h₂, ← sum_add_distrib]
  exact sum_congr rfl fun z _ ↦ by ring

private theorem clebschGordanPrefactor_succ_succ_left {d₁ d₂ d i₁ i₂ i : ℕ} (hd : d ≤ d₁ + d₂)
    (h₂ : i₂ ≤ d₂) :
    clebschGordanPrefactor (d₁ + 1) (d₂ + 1) d (i₁ + 1) i₂ i *
        (((d₁ + d₂ + d) / 2 + 2 : ℕ) : ℝ) =
      clebschGordanPrefactor d₁ d₂ d i₁ i₂ i *
        ((((d₁ + d₂ - d) / 2 + 1) * (i₁ + 1) * (d₂ + 1 - i₂) : ℕ) : ℝ) := by
  rw [clebschGordanPrefactor_def, clebschGordanPrefactor_def,
    show (d₁ + 1 + (d₂ + 1) - d) / 2 = (d₁ + d₂ - d) / 2 + 1 by omega,
    show (d₁ + 1 + d - (d₂ + 1)) / 2 = (d₁ + d - d₂) / 2 by omega,
    show (d₂ + 1 + d - (d₁ + 1)) / 2 = (d₂ + d - d₁) / 2 by omega,
    show (d₁ + 1 + (d₂ + 1) + d) / 2 + 1 = (d₁ + d₂ + d) / 2 + 1 + 1 by omega,
    show d₁ + 1 - (i₁ + 1) = d₁ - i₁ by omega, show d₂ + 1 - i₂ = d₂ - i₂ + 1 by omega]
  simp only [Nat.factorial_succ]
  push_cast
  field_simp
  ring

private theorem clebschGordanPrefactor_succ_succ_right {d₁ d₂ d i₁ i₂ i : ℕ} (hd : d ≤ d₁ + d₂)
    (h₁ : i₁ ≤ d₁) :
    clebschGordanPrefactor (d₁ + 1) (d₂ + 1) d i₁ (i₂ + 1) i *
        (((d₁ + d₂ + d) / 2 + 2 : ℕ) : ℝ) =
      clebschGordanPrefactor d₁ d₂ d i₁ i₂ i *
        ((((d₁ + d₂ - d) / 2 + 1) * (d₁ + 1 - i₁) * (i₂ + 1) : ℕ) : ℝ) := by
  rw [clebschGordanPrefactor_def, clebschGordanPrefactor_def,
    show (d₁ + 1 + (d₂ + 1) - d) / 2 = (d₁ + d₂ - d) / 2 + 1 by omega,
    show (d₁ + 1 + d - (d₂ + 1)) / 2 = (d₁ + d - d₂) / 2 by omega,
    show (d₂ + 1 + d - (d₁ + 1)) / 2 = (d₂ + d - d₁) / 2 by omega,
    show (d₁ + 1 + (d₂ + 1) + d) / 2 + 1 = (d₁ + d₂ + d) / 2 + 1 + 1 by omega,
    show d₂ + 1 - (i₂ + 1) = d₂ - i₂ by omega, show d₁ + 1 - i₁ = d₁ - i₁ + 1 by omega]
  simp only [Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The first term on the right of the recursion in the spins, times `√(j₁ + j₂ - j + 1)`, through
Racah's sum of the coefficient with spins `j₁ + ½` and `j₂ + ½`. -/
private theorem sqrt_mul_sqrt_mul_clebschGordan_pred_left {d₁ d₂ d i₁ i₂ i : ℕ}
    (h : IsTriad d₁ d₂ d) (h₁ : i₁ ≤ d₁ + 1) (h₂ : i₂ ≤ d₂ + 1) (hi : i ≤ d)
    (hm : 2 * i + d₁ + d₂ + 2 = 2 * i₁ + 2 * i₂ + d) :
    Real.sqrt (((d₁ + d₂ - d) / 2 + 1 : ℕ) : ℝ) *
        (Real.sqrt ((i₁ * (d₂ + 1 - i₂) : ℕ) : ℝ) * clebschGordan d₁ d₂ d (i₁ - 1) i₂ i) =
      Real.sqrt (((d₁ + d₂ + d) / 2 + 2 : ℕ) : ℝ) *
        Real.sqrt (clebschGordanPrefactor (d₁ + 1) (d₂ + 1) d i₁ i₂ i) *
        racahSum ((d₁ + d₂ - d) / 2) ((d₁ : ℝ) + 1 - i₁) i₂
          ((i₁ : ℝ) - ((d₁ + d₂ - d) / 2 : ℕ) - 1) ((d₂ : ℝ) - i₂ - ((d₁ + d₂ - d) / 2 : ℕ)) := by
  rcases i₁ with _ | i₁
  · -- At `m₁ = -j₁ - ½` every summand has a factorial of a negative integer from `c + z`.
    rw [racahSum, sum_eq_zero fun z hz ↦ ?_]
    · simp
    · rw [racahTerm, show ((0 : ℕ) : ℝ) - ((d₁ + d₂ - d) / 2 : ℕ) - 1 + z =
          (z : ℝ) - ((d₁ + d₂ - d) / 2 + 1 : ℕ) by push_cast; ring,
        invFactorial_natCast_sub_eq_zero_of_lt (x := z) (y := (d₁ + d₂ - d) / 2 + 1)
          (by simp only [mem_range] at hz; omega)]
      simp
  rcases h₂.lt_or_eq with h₂ | rfl
  · have hP := clebschGordanPrefactor_succ_succ_left (i₁ := i₁) (i := i) h.le_add
      (Nat.lt_succ_iff.1 h₂)
    rw [Nat.add_sub_cancel, clebschGordan_eq_sqrt_mul_racahSum h (by omega) (by omega) hi
      (by omega) (a := (d₁ : ℝ) + 1 - ((i₁ + 1 : ℕ) : ℝ))
      (c := ((i₁ + 1 : ℕ) : ℝ) - ((d₁ + d₂ - d) / 2 : ℕ) - 1) (by push_cast; ring) rfl
      (by push_cast; ring) rfl, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (Nat.cast_nonneg _)]
    congr 1
    push_cast at hP ⊢
    linear_combination -hP
  · -- At `m₂ = j₂ + ½` every summand has a factorial of a negative integer from `e + z`.
    rw [racahSum_eq_zero fun z hz ↦ Or.inr ⟨(d₁ + d₂ - d) / 2 - z, by
      rw [Nat.cast_sub hz]; push_cast; ring⟩]
    simp

/-- The second term on the right of the recursion in the spins, times `√(j₁ + j₂ - j + 1)`,
through Racah's sum of the coefficient with spins `j₁ + ½` and `j₂ + ½`. -/
private theorem sqrt_mul_sqrt_mul_clebschGordan_pred_right {d₁ d₂ d i₁ i₂ i : ℕ}
    (h : IsTriad d₁ d₂ d) (h₁ : i₁ ≤ d₁ + 1) (h₂ : i₂ ≤ d₂ + 1) (hi : i ≤ d)
    (hm : 2 * i + d₁ + d₂ + 2 = 2 * i₁ + 2 * i₂ + d) :
    Real.sqrt (((d₁ + d₂ - d) / 2 + 1 : ℕ) : ℝ) *
        (Real.sqrt (((d₁ + 1 - i₁) * i₂ : ℕ) : ℝ) * clebschGordan d₁ d₂ d i₁ (i₂ - 1) i) =
      Real.sqrt (((d₁ + d₂ + d) / 2 + 2 : ℕ) : ℝ) *
        Real.sqrt (clebschGordanPrefactor (d₁ + 1) (d₂ + 1) d i₁ i₂ i) *
        racahSum ((d₁ + d₂ - d) / 2) ((d₁ : ℝ) + 1 - i₁ - 1) ((i₂ : ℝ) - 1)
          ((i₁ : ℝ) - ((d₁ + d₂ - d) / 2 : ℕ) - 1 + 1)
          ((d₂ : ℝ) - i₂ - ((d₁ + d₂ - d) / 2 : ℕ) + 1) := by
  rcases i₂ with _ | i₂
  · -- At `m₂ = -j₂ - ½` every summand has a factorial of a negative integer from `b - z`.
    rw [racahSum, sum_eq_zero fun z _ ↦ ?_]
    · simp
    · rw [racahTerm, show ((0 : ℕ) : ℝ) - 1 - z = -(z : ℝ) - 1 by push_cast; ring,
        invFactorial_neg_natCast_sub_one]
      simp
  rcases h₁.lt_or_eq with h₁ | rfl
  · have hP := clebschGordanPrefactor_succ_succ_right (i₂ := i₂) (i := i) h.le_add
      (Nat.lt_succ_iff.1 h₁)
    rw [Nat.add_sub_cancel, clebschGordan_eq_sqrt_mul_racahSum h (by omega) (by omega) hi
      (by omega) (a := (d₁ : ℝ) + 1 - i₁ - 1) (b := ((i₂ + 1 : ℕ) : ℝ) - 1)
      (c := (i₁ : ℝ) - ((d₁ + d₂ - d) / 2 : ℕ) - 1 + 1)
      (e := (d₂ : ℝ) - ((i₂ + 1 : ℕ) : ℝ) - ((d₁ + d₂ - d) / 2 : ℕ) + 1) (by ring)
      (by push_cast; ring) (by ring) (by push_cast; ring), ← mul_assoc, ← mul_assoc]
    congr 1
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (Nat.cast_nonneg _)]
    congr 1
    push_cast at hP ⊢
    linear_combination -hP
  · -- At `m₁ = j₁ + ½` every summand has a factorial of a negative integer from `a - z`.
    rw [racahSum_eq_zero fun z _ ↦ Or.inl ⟨z, by push_cast; ring⟩]
    simp

/-- **The recursion in the spins** (DLMF 34.3.13, in Clebsch–Gordan form): lowering both spins
`j₁ + ½` and `j₂ + ½` by `½`,
`√((j₁ + j₂ + j + 2)(j₁ + j₂ - j + 1)) (j₁ + ½, m₁; j₂ + ½, m₂ | j m)` equals
`√((j₁ + m₁ + ½)(j₂ - m₂ + ½)) (j₁, m₁ - ½; j₂, m₂ + ½ | j m)
- √((j₁ - m₁ + ½)(j₂ + m₂ + ½)) (j₁, m₁ + ½; j₂, m₂ - ½ | j m)`, for all indices; a coefficient
with an index out of range is `0`, and so is the factor in front of it whenever the truncated
subtraction `i₁ - 1` or `i₂ - 1` would leave the range. -/
theorem sqrt_mul_clebschGordan_succ_succ (d₁ d₂ d i₁ i₂ i : ℕ) :
    Real.sqrt ((((d₁ + d₂ + d) / 2 + 2) * ((d₁ + d₂ + 2 - d) / 2) : ℕ) : ℝ) *
        clebschGordan (d₁ + 1) (d₂ + 1) d i₁ i₂ i =
      Real.sqrt ((i₁ * (d₂ + 1 - i₂) : ℕ) : ℝ) * clebschGordan d₁ d₂ d (i₁ - 1) i₂ i -
        Real.sqrt (((d₁ + 1 - i₁) * i₂ : ℕ) : ℝ) * clebschGordan d₁ d₂ d i₁ (i₂ - 1) i := by
  by_cases hs : IsTriad d₁ d₂ d ∧ i₁ ≤ d₁ + 1 ∧ i₂ ≤ d₂ + 1 ∧ i ≤ d ∧
      2 * i + d₁ + d₂ + 2 = 2 * i₁ + 2 * i₂ + d
  · obtain ⟨h, h₁, h₂, hi, hm⟩ := hs
    obtain ⟨hle, hle₁, hle₂, hev⟩ := isTriad_iff.1 h
    have hb : IsTriad (d₁ + 1) (d₂ + 1) d :=
      isTriad_iff.2 ⟨by omega, by omega, by omega, by rw [Nat.even_iff] at hev ⊢; omega⟩
    have hL : (d₁ + 1 + (d₂ + 1) - d) / 2 = (d₁ + d₂ - d) / 2 + 1 := by omega
    have hX : 0 < Real.sqrt (((d₁ + d₂ - d) / 2 + 1 : ℕ) : ℝ) := by positivity
    refine mul_left_cancel₀ hX.ne' ?_
    rw [mul_sub, sqrt_mul_sqrt_mul_clebschGordan_pred_left h h₁ h₂ hi hm,
      sqrt_mul_sqrt_mul_clebschGordan_pred_right h h₁ h₂ hi hm, ← mul_sub, ← racahSum_succ,
      clebschGordan_eq_sqrt_mul_racahSum hb h₁ h₂ hi (by omega) (a := (d₁ : ℝ) + 1 - i₁)
        (c := (i₁ : ℝ) - ((d₁ + d₂ - d) / 2 : ℕ) - 1)
        (e := (d₂ : ℝ) - i₂ - ((d₁ + d₂ - d) / 2 : ℕ)) (by push_cast; ring) rfl
        (by rw [hL]; push_cast; ring) (by rw [hL]; push_cast; ring), hL,
      show (d₁ + d₂ + 2 - d) / 2 = (d₁ + d₂ - d) / 2 + 1 by omega, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg _)]
    have hs := Real.mul_self_sqrt (Nat.cast_nonneg ((d₁ + d₂ - d) / 2 + 1) : (0 : ℝ) ≤ _)
    linear_combination (Real.sqrt (((d₁ + d₂ + d) / 2 + 2 : ℕ) : ℝ) *
      Real.sqrt (clebschGordanPrefactor (d₁ + 1) (d₂ + 1) d i₁ i₂ i) *
      racahSum ((d₁ + d₂ - d) / 2 + 1) ((d₁ : ℝ) + 1 - i₁) i₂
        ((i₁ : ℝ) - ((d₁ + d₂ - d) / 2 : ℕ) - 1) ((d₂ : ℝ) - i₂ - ((d₁ + d₂ - d) / 2 : ℕ))) * hs
  · -- Off the support every coefficient vanishes or stands behind the factor `0`; when only the
    -- coefficient on the left survives, `j₁ + j₂ - j + 1 = 0`.
    have e₀ : Real.sqrt ((((d₁ + d₂ + d) / 2 + 2) * ((d₁ + d₂ + 2 - d) / 2) : ℕ) : ℝ) *
        clebschGordan (d₁ + 1) (d₂ + 1) d i₁ i₂ i = 0 := by
      by_cases hb : IsTriad (d₁ + 1) (d₂ + 1) d ∧ i₁ ≤ d₁ + 1 ∧ i₂ ≤ d₂ + 1 ∧ i ≤ d ∧
          2 * i + (d₁ + 1) + (d₂ + 1) = 2 * i₁ + 2 * i₂ + d
      · obtain ⟨hb, h₁, h₂, hi, hm⟩ := hb
        have h : ¬IsTriad d₁ d₂ d := fun h ↦ hs ⟨h, h₁, h₂, hi, by omega⟩
        obtain ⟨hle, hle₁, hle₂, hev⟩ := isTriad_iff.1 hb
        rw [isTriad_iff, Nat.even_iff] at h
        rw [Nat.even_iff] at hev
        rw [show (d₁ + d₂ + 2 - d) / 2 = 0 by omega]
        simp
      · rw [clebschGordan_eq_zero_of_notMem_support hb, mul_zero]
    have e₁ : Real.sqrt ((i₁ * (d₂ + 1 - i₂) : ℕ) : ℝ) *
        clebschGordan d₁ d₂ d (i₁ - 1) i₂ i = 0 := by
      rcases Nat.eq_zero_or_pos i₁ with rfl | hpos
      · simp
      · rw [clebschGordan_eq_zero_of_notMem_support fun h' ↦
          hs ⟨h'.1, by omega, by omega, h'.2.2.2.1, by omega⟩, mul_zero]
    have e₂ : Real.sqrt (((d₁ + 1 - i₁) * i₂ : ℕ) : ℝ) *
        clebschGordan d₁ d₂ d i₁ (i₂ - 1) i = 0 := by
      rcases Nat.eq_zero_or_pos i₂ with rfl | hpos
      · simp
      · rw [clebschGordan_eq_zero_of_notMem_support fun h' ↦
          hs ⟨h'.1, by omega, by omega, h'.2.2.2.1, by omega⟩, mul_zero]
    rw [e₀, e₁, e₂, sub_zero]

/-! ### Raising at the top weight and lowering at the lowest weight -/

/-- The top coefficients `(j₁ m₁ j₂ m₂ | j₁ j₂ j j)` satisfy the two-term relation that says that
raising annihilates the top weight. -/
theorem clebschGordan_raising_top (d₁ d₂ d p l : ℕ) :
    Real.sqrt (((p + 1) * (d₁ - p) : ℕ) : ℝ) * clebschGordan d₁ d₂ d p (l + 1) d +
      Real.sqrt (((l + 1) * (d₂ - l) : ℕ) : ℝ) * clebschGordan d₁ d₂ d (p + 1) l d = 0 := by
  simpa using (clebschGordan_raising d₁ d₂ d p l d).symm

/-- One summand of the lowering of the lowest weight, reflected to the raising of the top
weight. -/
private theorem sqrt_mul_clebschGordan_succ_zero_left {d₁ d₂ d p q : ℕ} (hp : p ≤ d₁)
    (hq : q ≤ d₂) :
    Real.sqrt (((p + 1) * (d₁ - p) : ℕ) : ℝ) * clebschGordan d₁ d₂ d (p + 1) q 0 =
      (-1) ^ ((d₁ + d₂ - d) / 2) * (Real.sqrt (((d₁ - p) * (d₁ + 1 - (d₁ - p)) : ℕ) : ℝ) *
        clebschGordan d₁ d₂ d (d₁ - p - 1) (d₂ - q) d) := by
  rcases hp.lt_or_eq with hp | rfl
  · rw [clebschGordan_reflect (Nat.succ_le_of_lt hp) hq (Nat.zero_le d),
      show d₁ - (p + 1) = d₁ - p - 1 by omega, Nat.sub_zero,
      show d₁ + 1 - (d₁ - p) = p + 1 by omega, mul_comm (d₁ - p)]
    ring
  · simp

/-- The other summand of the lowering of the lowest weight, reflected to the raising of the top
weight. -/
private theorem sqrt_mul_clebschGordan_succ_zero_right {d₁ d₂ d p q : ℕ} (hp : p ≤ d₁)
    (hq : q ≤ d₂) :
    Real.sqrt (((q + 1) * (d₂ - q) : ℕ) : ℝ) * clebschGordan d₁ d₂ d p (q + 1) 0 =
      (-1) ^ ((d₁ + d₂ - d) / 2) * (Real.sqrt (((d₂ - q) * (d₂ + 1 - (d₂ - q)) : ℕ) : ℝ) *
        clebschGordan d₁ d₂ d (d₁ - p) (d₂ - q - 1) d) := by
  rcases hq.lt_or_eq with hq | rfl
  · rw [clebschGordan_reflect hp (Nat.succ_le_of_lt hq) (Nat.zero_le d),
      show d₂ - (q + 1) = d₂ - q - 1 by omega, Nat.sub_zero,
      show d₂ + 1 - (d₂ - q) = q + 1 by omega, mul_comm (d₂ - q)]
    ring
  · simp

/-- **Lowering annihilates the lowest weight**: `J₋ w_{j, -j} = 0` in coefficients. -/
private theorem clebschGordan_lowering_zero (d₁ d₂ d p q : ℕ) :
    Real.sqrt (((p + 1) * (d₁ - p) : ℕ) : ℝ) * clebschGordan d₁ d₂ d (p + 1) q 0 +
      Real.sqrt (((q + 1) * (d₂ - q) : ℕ) : ℝ) * clebschGordan d₁ d₂ d p (q + 1) 0 = 0 := by
  by_cases hp : p ≤ d₁
  · by_cases hq : q ≤ d₂
    · rw [sqrt_mul_clebschGordan_succ_zero_left hp hq, sqrt_mul_clebschGordan_succ_zero_right hp hq,
        ← mul_add, ← clebschGordan_raising_truncated]
      simp
    · rw [clebschGordan_eq_zero_of_lt_right (by omega), clebschGordan_eq_zero_of_lt_right
        (by omega)]
      simp
  · rw [clebschGordan_eq_zero_of_lt_left (by omega), clebschGordan_eq_zero_of_lt_left
      (by omega)]
    simp

/-- The lowering recursion [Edmonds, (3.5.9)] with the coupled index lowered, for all indices;
at `i = 0` it says that lowering annihilates the lowest weight. -/
theorem clebschGordan_lowering_truncated (d₁ d₂ d p q i : ℕ) :
    Real.sqrt ((i * (d + 1 - i) : ℕ) : ℝ) * clebschGordan d₁ d₂ d p q (i - 1) =
      Real.sqrt (((p + 1) * (d₁ - p) : ℕ) : ℝ) * clebschGordan d₁ d₂ d (p + 1) q i +
        Real.sqrt (((q + 1) * (d₂ - q) : ℕ) : ℝ) * clebschGordan d₁ d₂ d p (q + 1) i := by
  rcases i with _ | i
  · rw [clebschGordan_lowering_zero]
    simp
  · simpa [Nat.add_sub_add_right] using clebschGordan_lowering d₁ d₂ d p q i

end TauCeti.SU2
