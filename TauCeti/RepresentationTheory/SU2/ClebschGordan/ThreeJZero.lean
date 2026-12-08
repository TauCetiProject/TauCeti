/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.ClebschGordan.ThreeJ
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.WellPoisedSums
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The 3-j symbol with vanishing magnetic quantum numbers

For integer spins `l₁, l₂, l₃` the 3-j symbol `(l₁ l₂ l₃; 0 0 0)` vanishes when `l₁ + l₂ + l₃` is
odd (`TauCeti.SU2.threeJ_zero_zero_zero_of_odd`). This file evaluates it when the sum is even,
`l₁ + l₂ + l₃ = 2g` [Edmonds, (3.7.17)]:

`(l₁ l₂ l₃; 0 0 0) = (-1)^g √((2g - 2l₁)! (2g - 2l₂)! (2g - 2l₃)! / (2g + 1)!)
g! / ((g - l₁)! (g - l₂)! (g - l₃)!)`.

With `a = g - l₁`, `b = g - l₂` and `c = g - l₃`, Racah's single sum for this symbol is the
alternating sum `∑ z, (-1)^z / (z! (2c - z)! (b + c - z)! (a + c - z)! (z + b - c)! (z + a - c)!)`.
Multiplied by `(2c)! ((b + c)! (a + c)!)²` its summand is
`(-1)^z C(2c, z) (-l₁)_z (-l₁)_{2c - z} (-l₂)_z (-l₂)_{2c - z}`, the summand of the polynomial
Dixon sum of length `2c` (`TauCeti.sum_dixon_even`) at the parameters `-l₁` and `-l₂`, whose value
`C(2c, c) c! (-l₁)_c (-l₂)_c (-g)_c` gives the closed form
`(-1)^c g! / (a! b! c! l₁! l₂! l₃!)` of Racah's sum.

## Main results

* `TauCeti.SU2.sum_clebschGordanTerm_zero`: Racah's sum for vanishing magnetic numbers in closed
  form.
* `TauCeti.SU2.threeJ_zero_zero_zero_add`: the value of the symbol, parametrized by
  `a, b, c`, with no hypotheses.
* `TauCeti.SU2.threeJ_zero_zero_zero_of_even`: the value of the symbol for an admissible triple of
  integer spins with even sum [Edmonds, (3.7.17)], (DLMF 34.3.5).

## References

* [Edmonds] A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press,
  1957, §3.7, (3.7.17), p. 50. Equation numbers and pages refer to the 1957 printing.
* NIST Digital Library of Mathematical Functions, §34.3, (34.3.5), <https://dlmf.nist.gov/34.3>.

The statement of `threeJ_zero_zero_zero_of_even` follows the prior formalization lean-SFVK of
B. J. Braams (<https://github.com/bjbraams/lean-SFVK>, Apache-2.0), file
`SFVK/ClebschGordan/ThreeJ.lean`; the proof, from Racah's sum and Dixon's identity, is new.
-/

public section

namespace TauCeti.SU2

open Finset Polynomial
open scoped Nat

/-- Racah's summand for vanishing magnetic numbers, multiplied by `(2c)! ((b + c)! (a + c)!)²`,
is the summand of the polynomial Dixon sum of length `2c` at the parameters `-(b + c)` and
`-(a + c)`. -/
private theorem clebschGordanTerm_zero_mul (a b c : ℕ) {z : ℕ} (hz : z ≤ 2 * c) :
    clebschGordanTerm (2 * (b + c)) (2 * (a + c)) (2 * (a + b)) (b + c) (a + c) z *
        (((2 * c)! * ((b + c)! * (a + c)!) ^ 2 : ℕ) : ℝ) =
      (-1) ^ z * ((2 * c).choose z : ℝ) *
        (ascPochhammer ℝ z).eval (-((b + c : ℕ) : ℝ)) *
        (ascPochhammer ℝ (2 * c - z)).eval (-((b + c : ℕ) : ℝ)) *
        ((ascPochhammer ℝ z).eval (-((a + c : ℕ) : ℝ)) *
          (ascPochhammer ℝ (2 * c - z)).eval (-((a + c : ℕ) : ℝ))) := by
  have hL : (2 * (b + c) + 2 * (a + c) - 2 * (a + b)) / 2 = 2 * c := by omega
  have h₁ : 2 * (b + c) - (b + c) = b + c := by omega
  have h₂ : 2 * (a + c) - (a + c) = a + c := by omega
  have hs (x : ℝ) :
      ((-1 : ℝ) ^ z * (-1) ^ z) * ((-1 : ℝ) ^ (2 * c - z) * (-1) ^ (2 * c - z)) * x = x := by
    rw [← pow_add, ← pow_add, ← pow_add, Even.neg_one_pow ⟨z + (2 * c - z), by ring⟩, one_mul]
  simp only [ascPochhammer_eval_neg_natCast]
  by_cases h : 2 * c ≤ z + (b + c) ∧ 2 * c ≤ z + (a + c) ∧ z ≤ b + c ∧ z ≤ a + c
  · obtain ⟨h3, h4, h5, h6⟩ := h
    rw [clebschGordanTerm_eq (a := 2 * c - z) (b := b + c - z) (c := a + c - z)
      (e := b + c - (2 * c - z)) (f := a + c - (2 * c - z)) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)]
    have e0 := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_factorial_mul_factorial hz)
    have e1 := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_factorial_mul_factorial h5)
    have e2 := congrArg (Nat.cast : ℕ → ℝ)
      (Nat.choose_mul_factorial_mul_factorial (show 2 * c - z ≤ b + c by omega))
    have e3 := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_factorial_mul_factorial h6)
    have e4 := congrArg (Nat.cast : ℕ → ℝ)
      (Nat.choose_mul_factorial_mul_factorial (show 2 * c - z ≤ a + c by omega))
    push_cast at e0 e1 e2 e3 e4 ⊢
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity), ← e0]
    have key : (((b + c)! : ℝ) * (a + c)!) ^ 2 =
        ((b + c).choose z * z ! * (b + c - z)!) *
          ((b + c).choose (2 * c - z) * (2 * c - z)! * (b + c - (2 * c - z))!) *
          (((a + c).choose z * z ! * (a + c - z)!) *
            ((a + c).choose (2 * c - z) * (2 * c - z)! * (a + c - (2 * c - z))!)) := by
      rw [e1, e2, e3, e4]
      ring
    rw [key]
    refine (hs _).symm.trans ?_
    ring
  · rw [clebschGordanTerm_eq_zero (by rw [hL, h₁, h₂]; exact h), zero_mul]
    simp only [not_and_or, not_le] at h
    rcases h with h | h | h | h
    · rw [Nat.choose_eq_zero_of_lt (show b + c < 2 * c - z by omega)]
      simp
    · rw [Nat.choose_eq_zero_of_lt (show a + c < 2 * c - z by omega)]
      simp
    · rw [Nat.choose_eq_zero_of_lt h]
      simp
    · rw [Nat.choose_eq_zero_of_lt h]
      simp

/-- Racah's sum for vanishing magnetic numbers, in closed form: this is Dixon's identity
`∑ₖ (-1)ᵏ C(a + b, a + k) C(b + c, b + k) C(c + a, c + k) = (a + b + c)! / (a! b! c!)`. -/
theorem sum_clebschGordanTerm_zero (a b c : ℕ) :
    ∑ z ∈ range (2 * c + 1),
        clebschGordanTerm (2 * (b + c)) (2 * (a + c)) (2 * (a + b)) (b + c) (a + c) z =
      (-1) ^ c * (a + b + c)! /
        ((a ! * b ! * c ! * ((b + c)! * (a + c)! * (a + b)!) : ℕ) : ℝ) := by
  have hsum : (∑ z ∈ range (2 * c + 1),
      clebschGordanTerm (2 * (b + c)) (2 * (a + c)) (2 * (a + b)) (b + c) (a + c) z) *
        (((2 * c)! * ((b + c)! * (a + c)!) ^ 2 : ℕ) : ℝ) =
      (c.centralBinom * c ! : ℕ) * (ascPochhammer ℝ c).eval (-((b + c : ℕ) : ℝ)) *
        (ascPochhammer ℝ c).eval (-((a + c : ℕ) : ℝ)) *
        (ascPochhammer ℝ c).eval (-((b + c : ℕ) : ℝ) + -((a + c : ℕ) : ℝ) + c) := by
    rw [sum_mul, ← sum_dixon_even]
    exact sum_congr rfl fun z hz ↦
      clebschGordanTerm_zero_mul a b c (Nat.lt_succ_iff.1 (mem_range.1 hz))
  have hg : -((b + c : ℕ) : ℝ) + -((a + c : ℕ) : ℝ) + c = -((a + b + c : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hg] at hsum
  simp only [ascPochhammer_eval_neg_natCast] at hsum
  have e0 := congrArg (Nat.cast : ℕ → ℝ) (Nat.centralBinom_eq_two_mul_choose c ▸
    Nat.choose_mul_factorial_mul_factorial (show c ≤ 2 * c by omega))
  have e1 := congrArg (Nat.cast : ℕ → ℝ)
    (Nat.choose_mul_factorial_mul_factorial (show c ≤ b + c by omega))
  have e2 := congrArg (Nat.cast : ℕ → ℝ)
    (Nat.choose_mul_factorial_mul_factorial (show c ≤ a + c by omega))
  have e3 := congrArg (Nat.cast : ℕ → ℝ)
    (Nat.choose_mul_factorial_mul_factorial (show c ≤ a + b + c by omega))
  rw [show 2 * c - c = c by omega] at e0
  rw [Nat.add_sub_cancel] at e1 e2 e3
  have hs (x : ℝ) : (-1 : ℝ) ^ c * (-1) ^ c * x = x := by
    rw [← pow_add, Even.neg_one_pow ⟨c, rfl⟩, one_mul]
  push_cast at e0 e1 e2 e3 hsum ⊢
  rw [eq_div_of_mul_eq (by positivity) hsum, div_eq_div_iff (by positivity) (by positivity),
    ← e0, ← e1, ← e2, ← e3]
  refine Eq.trans ?_ (hs _)
  ring

/-- **Vanishing magnetic numbers, even sum**, parametrized by `a = g - l₁`, `b = g - l₂` and
`c = g - l₃`, so that `(l₁, l₂, l₃) = (b + c, a + c, a + b)` runs over all triples of integer
spins that satisfy the triangle inequalities and have the even sum `2g = 2 (a + b + c)`:
`(l₁ l₂ l₃; 0 0 0) = (-1)^g √((2a)! (2b)! (2c)! / (2g + 1)!) g! / (a! b! c!)`. -/
theorem threeJ_zero_zero_zero_add (a b c : ℕ) :
    threeJ (2 * (b + c)) (2 * (a + c)) (2 * (a + b)) (b + c) (a + c) (a + b) =
      (-1) ^ (a + b + c) *
        Real.sqrt ((((2 * a)! * (2 * b)! * (2 * c)! : ℕ) : ℝ) / ((2 * (a + b + c) + 1)! : ℕ)) *
        ((a + b + c)! / ((a ! * b ! * c ! : ℕ) : ℝ)) := by
  have ht : IsTriad (2 * (b + c)) (2 * (a + c)) (2 * (a + b)) :=
    isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨2 * (a + b + c), by ring⟩⟩
  rw [threeJ_eq_racahSum ht (by omega) (by omega) (by omega), triangleCoefficient_def,
    show (2 * (b + c) + 2 * (a + c) - 2 * (a + b)) / 2 = 2 * c by omega,
    show (2 * (b + c) + 2 * (a + b) - 2 * (a + c)) / 2 = 2 * b by omega,
    show (2 * (a + c) + 2 * (a + b) - 2 * (b + c)) / 2 = 2 * a by omega,
    show (2 * (b + c) + 2 * (a + c) + 2 * (a + b)) / 2 = 2 * (a + b + c) by omega,
    show 2 * (b + c) - (b + c) = b + c by omega, show 2 * (a + c) - (a + c) = a + c by omega,
    show 2 * (a + b) - (a + b) = a + b by omega, sum_clebschGordanTerm_zero,
    show (b + c)! * (b + c)! * (a + c)! * (a + c)! * (a + b)! * (a + b)! =
      ((b + c)! * (a + c)! * (a + b)!) ^ 2 by ring,
    Nat.cast_pow, Real.sqrt_sq (by positivity),
    show (2 * c)! * (2 * b)! * (2 * a)! = (2 * a)! * (2 * b)! * (2 * c)! by ring]
  have hs : (-1 : ℝ) ^ (2 * b + 2 * (2 * (a + b)) - (a + b)) * (-1) ^ c = (-1) ^ (a + b + c) := by
    rw [← pow_add]
    exact neg_one_pow_congr (by rw [Nat.even_iff, Nat.even_iff]; omega)
  rw [← hs]
  push_cast
  field_simp

/-- **Vanishing magnetic numbers, even sum** (Edmonds (3.7.17); DLMF 34.3.5): for integer spins
`l₁, l₂, l₃` that form an admissible triple and have the even sum `l₁ + l₂ + l₃ = 2g`,
`(l₁ l₂ l₃; 0 0 0) = (-1)^g √((2g - 2l₁)! (2g - 2l₂)! (2g - 2l₃)! / (2g + 1)!)
g! / ((g - l₁)! (g - l₂)! (g - l₃)!)`. -/
theorem threeJ_zero_zero_zero_of_even {l₁ l₂ l₃ g : ℕ} (h : IsTriad (2 * l₁) (2 * l₂) (2 * l₃))
    (hg : l₁ + l₂ + l₃ = 2 * g) :
    threeJ (2 * l₁) (2 * l₂) (2 * l₃) l₁ l₂ l₃ =
      (-1) ^ g * Real.sqrt ((((2 * g - 2 * l₁)! * (2 * g - 2 * l₂)! *
          (2 * g - 2 * l₃)! : ℕ) : ℝ) / ((2 * g + 1)! : ℕ)) *
        (g ! / ((g - l₁)! * (g - l₂)! * (g - l₃)! : ℕ)) := by
  obtain ⟨h₁, h₂, h₃, -⟩ := isTriad_iff.1 h
  have key := threeJ_zero_zero_zero_add (g - l₁) (g - l₂) (g - l₃)
  rwa [show g - l₁ + (g - l₂) + (g - l₃) = g by omega, show g - l₂ + (g - l₃) = l₁ by omega,
    show g - l₁ + (g - l₃) = l₂ by omega, show g - l₁ + (g - l₂) = l₃ by omega,
    show 2 * (g - l₁) = 2 * g - 2 * l₁ by omega, show 2 * (g - l₂) = 2 * g - 2 * l₂ by omega,
    show 2 * (g - l₃) = 2 * g - 2 * l₃ by omega] at key

end TauCeti.SU2
