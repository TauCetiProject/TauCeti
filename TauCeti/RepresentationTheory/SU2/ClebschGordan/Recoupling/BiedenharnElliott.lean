/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.ClebschGordan.Recoupling.SixJ
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Parity
import TauCeti.RepresentationTheory.SU2.ClebschGordan.Recoupling.Pentagon

/-!
# The Biedenharn–Elliott identity

* `TauCeti.SU2.sixJ_mul_sixJ_biedenharnElliott`: **the Biedenharn–Elliott identity**
  [Edmonds, (6.2.12)]; DLMF 34.5.16; [VK, §8.4.8],
  `(-1)^Φ {j₁ j₂ j₃; l₁ l₂ l₃} {j₁' j₂' j₃; l₁ l₂ l₃'} = Σ_j (-1)^{l₃ + l₃' + j} (2j + 1)
  {j₁ j₁' j; j₂' j₂ j₃} {l₃ l₃' j; j₁' j₁ l₂} {l₃ l₃' j; j₂' j₂ l₁}`
  with `Φ = j₁ + j₂ + j₃ + j₁' + j₂' + l₁ + l₂`, the sum over all `j ≤ j₁ + j₁'`. In Lean the
  nine arguments are the doubled spins `2j₁, 2j₂, 2j₃, 2l₁, 2l₂, 2l₃, 2j₁', 2j₂', 2l₃'`, in this
  order, and `x = 2j`, so the weight `2j + 1` is `x + 1`. The identity has no hypotheses: where
  `2Φ` is odd, so that `Φ` is not an integer, both sides are `0`.

## Proof

The identity is the pentagon of recouplings of four spins,
`TauCeti.SU2.recouplingCoefficient_pentagon`, for the spins `j₁, j₂, j₂', l₃'` of total spin
`l₂`, with `j₃, j₁', l₁, l₃, j` in the roles of the intermediate spins `j₁₂, j₁₂₃, j₃₄, j₂₃₄, j₂₃`.
The recoupling theorem `TauCeti.SU2.recouplingCoefficient_eq_sixJ` turns its five recoupling
coefficients into 6-j symbols, and the symmetries of the 6-j symbol bring them to the stated
ones. Wherever a term is nonzero, the triples of `{j₁ j₁' j; j₂' j₂ j₃}` are admissible and fix
the signs by a parity identity. In the doubled arguments the common factor is
`±√((j₁' + 1)(l₁ + 1)) √((j₃ + 1)(l₃ + 1))`; it is nonzero and cancels. The sum over
`j ≤ j₂ + j₂'` becomes the sum over `j ≤ j₁ + j₁'`, as the terms with
`j > min(j₁ + j₁', j₂ + j₂')` vanish.

## Prior formalizations

The statement of `TauCeti.SU2.sixJ_mul_sixJ_biedenharnElliott`, with this name, follows the prior
formalization lean-SFVK of B. J. Braams (<https://github.com/bjbraams/lean-SFVK>, Apache-2.0),
commit `2a512fe`, file `SFVK/ClebschGordan/SixJ.lean`, where it is stated, with the hypothesis
that `2Φ` is even, without proof.

lean-DLMF of B. J. Braams (<https://github.com/bjbraams/lean-DLMF>, Apache-2.0), commit
`6f46232`, file `DLMF/WignerSymbols/SixJ.lean`, proves the identity for rational spins as
`wigner6j_biedenharn_elliott`, with no hypothesis on `Φ`. There both sides are multiplied by a 3-j
symbol. DLMF 34.5.23 expands each product of a 3-j and a 6-j symbol into a sum of products of
three 3-j symbols, twice on the left and three times in each term on the right, and the
orthogonality of the 3-j symbols collapses the sum over `j`. A phase identity matches the two
expansions, and `Σ (3-j symbol)² = 1` removes the 3-j factor. Both proofs rest on the
completeness of the coupled basis of two spins. This proof uses it through the recoupling
expansion and the recoupling theorem in the product basis, in the pentagon, and uses neither
DLMF 34.5.23 nor the 3-j symbol.

The relation to the pentagon `TauCeti.UqSl2.sixJ_pentagon` for the quantum group `U_q(sl₂)` is
described in `TauCeti.RepresentationTheory.SU2.ClebschGordan.Recoupling.Pentagon`.

## References

* [Edmonds] A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press,
  1957, §6.1 and (6.2.12), p. 97.
* [VK] N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, Kluwer, 1991, §8.4.8, p. 539.
* NIST Digital Library of Mathematical Functions, (34.5.16), <https://dlmf.nist.gov/34.5.E16>.
-/

public section

namespace TauCeti.SU2

open Finset

/-! ### The Biedenharn–Elliott identity -/

/-- The square roots that the recoupling theorem puts in a term of the Biedenharn–Elliott identity,
in the doubled arguments: `√((j₃ + 1)(x + 1)) √((j₁' + 1)(l₃ + 1)) √((x + 1)(l₁ + 1)) =
√((j₁' + 1)(l₁ + 1)) √((j₃ + 1)(l₃ + 1)) (x + 1)`. -/
private theorem sqrt_mul_sqrt_mul_sqrt (j₃ l₁ l₃ j₁' x : ℕ) :
    Real.sqrt ((j₃ + 1) * (x + 1)) * Real.sqrt ((j₁' + 1) * (l₃ + 1)) *
        Real.sqrt ((x + 1) * (l₁ + 1)) =
      Real.sqrt ((j₁' + 1) * (l₁ + 1)) * Real.sqrt ((j₃ + 1) * (l₃ + 1)) * ((x + 1 : ℕ) : ℝ) := by
  have hx := Real.mul_self_sqrt (show (0 : ℝ) ≤ x + 1 by positivity)
  simp (disch := positivity) only [Real.sqrt_mul, Nat.cast_add_one]
  linear_combination Real.sqrt ((j₃ : ℝ) + 1) * Real.sqrt ((j₁' : ℝ) + 1) *
    Real.sqrt ((l₃ : ℝ) + 1) * Real.sqrt ((l₁ : ℝ) + 1) * hx

/-- The signs that the recoupling theorem puts in a term of the Biedenharn–Elliott identity, in the
doubled arguments: if the triples `(j₁ j₂ j₃)`, `(j₂' j₁' j₃)` and `(j₂' j₂ x)` have even
perimeters, `(-1)^{(j₁ + j₂ + j₂' + j₁')/2} (-1)^{(j₁ + x + l₃' + l₂)/2}
(-1)^{(j₂ + j₂' + l₃' + l₃)/2}` is `(-1)^{(j₃ + j₂' + l₃' + l₂)/2 + (j₁ + j₂ + l₁ + l₂)/2}` times
`(-1)^{(j₁ + j₂ + j₃ + j₁' + j₂' + l₁ + l₂)/2} (-1)^{(l₃ + l₃' + x)/2}`. -/
private theorem neg_one_pow_mul_neg_one_pow_mul_neg_one_pow (j₁ j₂ j₃ l₁ l₂ l₃ j₁' j₂' l₃' x : ℕ)
    (h₁ : Even (j₁ + j₂ + j₃)) (h₂ : Even (j₂' + j₁' + j₃)) (h₃ : Even (j₂' + j₂ + x)) :
    (-1 : ℝ) ^ ((j₁ + j₂ + j₂' + j₁') / 2) * (-1) ^ ((j₁ + x + l₃' + l₂) / 2) *
        (-1) ^ ((j₂ + j₂' + l₃' + l₃) / 2) =
      (-1) ^ ((j₃ + j₂' + l₃' + l₂) / 2 + (j₁ + j₂ + l₁ + l₂) / 2) *
        (-1) ^ ((j₁ + j₂ + j₃ + j₁' + j₂' + l₁ + l₂) / 2) * (-1) ^ ((l₃ + l₃' + x) / 2) := by
  -- With the three perimeters written `k + k`, the exponents differ by the even number
  -- `j₃ + l₁ + l₂`; `omega` sees only these three witnesses.
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂⟩ := h₂
  obtain ⟨k₃, hk₃⟩ := h₃
  have hE : (j₃ + j₂' + l₃' + l₂) / 2 + (j₁ + j₂ + l₁ + l₂) / 2 +
      (j₁ + j₂ + j₃ + j₁' + j₂' + l₁ + l₂) / 2 + (l₃ + l₃' + x) / 2 =
        (j₁ + j₂ + j₂' + j₁') / 2 + (j₁ + x + l₃' + l₂) / 2 + (j₂ + j₂' + l₃' + l₃) / 2 +
          2 * ((j₃ + l₁ + l₂) / 2) := by
    omega
  simp only [← pow_add, hE, neg_one_pow_add_two_mul]

/-- A term of the three-recoupling side of the pentagon
`TauCeti.SU2.recouplingCoefficient_pentagon`, for the four spins `j₁, j₂, j₂', l₃'` of total spin
`l₂`, with `j₃, j₁', l₁, l₃, j` in the roles of `j₁₂, j₁₂₃, j₃₄, j₂₃₄, j₂₃` (the arguments are
the doubled spins, and `x = 2j`). By the recoupling theorem it is, in the doubled arguments,
`±√((j₁' + 1)(l₁ + 1)) √((j₃ + 1)(l₃ + 1))` times the term `x` of the Biedenharn–Elliott
identity, with a sign that does not depend on `x`. -/
private theorem recouplingCoefficient_mul_recouplingCoefficient_mul_recouplingCoefficient
    (j₁ j₂ j₃ l₁ l₂ l₃ j₁' j₂' l₃' x : ℕ) :
    recouplingCoefficient j₁ j₂ j₂' j₃ x j₁' j₁' * recouplingCoefficient j₁ x l₃' j₁' l₃ l₂ l₂ *
        recouplingCoefficient j₂ j₂' l₃' x l₁ l₃ l₃ =
      (-1) ^ ((j₃ + j₂' + l₃' + l₂) / 2 + (j₁ + j₂ + l₁ + l₂) / 2) *
        (-1) ^ ((j₁ + j₂ + j₃ + j₁' + j₂' + l₁ + l₂) / 2) *
        (Real.sqrt ((j₁' + 1) * (l₁ + 1)) * Real.sqrt ((j₃ + 1) * (l₃ + 1))) *
        ((-1) ^ ((l₃ + l₃' + x) / 2) * ((x + 1 : ℕ) : ℝ) * sixJ j₁ j₁' x j₂' j₂ j₃ *
          sixJ l₃ l₃' x j₁' j₁ l₂ * sixJ l₃ l₃' x j₂' j₂ l₁) := by
  have h₁ : sixJ j₁ j₂ j₃ j₂' j₁' x = sixJ j₁ j₁' x j₂' j₂ j₃ :=
    (sixJ_cycle_columns j₁ j₂ j₃ j₂' j₁' x).trans <|
      (sixJ_swap_rows j₂ j₃ j₁ j₁' x j₂').trans <|
      (sixJ_cycle_columns j₁' x j₁ j₂ j₃ j₂').trans <| sixJ_cycle_columns x j₁ j₁' j₃ j₂' j₂
  have h₂ : sixJ j₁ x j₁' l₃' l₂ l₃ = sixJ l₃ l₃' x j₁' j₁ l₂ :=
    (sixJ_cycle_columns j₁ x j₁' l₃' l₂ l₃).trans <|
      (sixJ_cycle_columns x j₁' j₁ l₂ l₃ l₃').trans <| sixJ_swap_rows j₁' j₁ x l₃ l₃' l₂
  have h₃ : sixJ j₂ j₂' x l₃' l₃ l₁ = sixJ l₃ l₃' x j₂' j₂ l₁ :=
    (sixJ_swap_columns j₂ j₂' x l₃' l₃ l₁).trans <| sixJ_swap_rows j₂' j₂ x l₃ l₃' l₁
  rw [recouplingCoefficient_eq_sixJ _ _ _ _ _ _ le_rfl,
    recouplingCoefficient_eq_sixJ _ _ _ _ _ _ le_rfl,
    recouplingCoefficient_eq_sixJ _ _ _ _ _ _ le_rfl, h₁, h₂, h₃]
  -- Off the support of `{j₁ j₁' j; j₂' j₂ j₃}` both sides vanish; on it, its triples fix the signs.
  by_cases t : IsTriad j₁ j₁' x ∧ IsTriad j₁ j₂ j₃ ∧ IsTriad j₂' j₁' j₃ ∧ IsTriad j₂' j₂ x
  swap
  · rw [sixJ_eq_zero_of_not_isTriad t]
    ring
  calc _ = (-1 : ℝ) ^ ((j₁ + j₂ + j₂' + j₁') / 2) * (-1) ^ ((j₁ + x + l₃' + l₂) / 2) *
        (-1) ^ ((j₂ + j₂' + l₃' + l₃) / 2) *
        (Real.sqrt ((j₃ + 1) * (x + 1)) * Real.sqrt ((j₁' + 1) * (l₃ + 1)) *
          Real.sqrt ((x + 1) * (l₁ + 1))) *
        (sixJ j₁ j₁' x j₂' j₂ j₃ * sixJ l₃ l₃' x j₁' j₁ l₂ * sixJ l₃ l₃' x j₂' j₂ l₁) := by ring
    _ = _ := by
      rw [neg_one_pow_mul_neg_one_pow_mul_neg_one_pow j₁ j₂ j₃ l₁ l₂ l₃ j₁' j₂' l₃' x t.2.1.even
        t.2.2.1.even t.2.2.2.even, sqrt_mul_sqrt_mul_sqrt]
      ring

/-- **The Biedenharn–Elliott identity** [Edmonds, (6.2.12)]; DLMF 34.5.16; [VK, §8.4.8]:
`(-1)^Φ {j₁ j₂ j₃; l₁ l₂ l₃} {j₁' j₂' j₃; l₁ l₂ l₃'} =
Σ_j (-1)^{l₃ + l₃' + j} (2j + 1) {j₁ j₁' j; j₂' j₂ j₃} {l₃ l₃' j; j₁' j₁ l₂} {l₃ l₃' j; j₂' j₂ l₁}`
with `Φ = j₁ + j₂ + j₃ + j₁' + j₂' + l₁ + l₂`, the sum over all `j ≤ j₁ + j₁'`. The nine
arguments are the doubled spins `2j₁, 2j₂, 2j₃, 2l₁, 2l₂, 2l₃, 2j₁', 2j₂', 2l₃'`, in this order,
and `x = 2j`. The weight `2j + 1` is `x + 1`, and the signs are written with the halves of the
sums of doubled spins, which are `(-1)^Φ` and `(-1)^{l₃ + l₃' + j}` wherever a term is nonzero.
The identity has no hypotheses: where `2Φ` is odd (`Φ` not an integer), both sides are `0`. -/
theorem sixJ_mul_sixJ_biedenharnElliott (j₁ j₂ j₃ l₁ l₂ l₃ j₁' j₂' l₃' : ℕ) :
    (-1) ^ ((j₁ + j₂ + j₃ + j₁' + j₂' + l₁ + l₂) / 2) * sixJ j₁ j₂ j₃ l₁ l₂ l₃ *
        sixJ j₁' j₂' j₃ l₁ l₂ l₃' =
      ∑ x ∈ Finset.range (j₁ + j₁' + 1),
        (-1) ^ ((l₃ + l₃' + x) / 2) * ((x + 1 : ℕ) : ℝ) * sixJ j₁ j₁' x j₂' j₂ j₃ *
          sixJ l₃ l₃' x j₁' j₁ l₂ * sixJ l₃ l₃' x j₂' j₂ l₁ := by
  -- Outside `x ≤ min (j₁ + j₁') (j₂ + j₂')` the triple `(j₁ j₁' x)` or `(j₂' j₂ x)` fails, so the
  -- pentagon's sum over `x ≤ j₂ + j₂'` is the sum over `x ≤ j₁ + j₁'`.
  have hT : ∀ x ≥ min (j₁ + j₁') (j₂ + j₂') + 1, (-1 : ℝ) ^ ((l₃ + l₃' + x) / 2) *
      ((x + 1 : ℕ) : ℝ) * sixJ j₁ j₁' x j₂' j₂ j₃ * sixJ l₃ l₃' x j₁' j₁ l₂ *
        sixJ l₃ l₃' x j₂' j₂ l₁ = 0 := fun x hx ↦ by
    rw [sixJ_eq_zero_of_not_isTriad fun H ↦ by
      have := H.1.le_add
      have := H.2.2.2.le_add
      omega]
    ring
  have hsum : ∑ x ∈ range (j₂ + j₂' + 1), (-1 : ℝ) ^ ((l₃ + l₃' + x) / 2) * ((x + 1 : ℕ) : ℝ) *
      sixJ j₁ j₁' x j₂' j₂ j₃ * sixJ l₃ l₃' x j₁' j₁ l₂ * sixJ l₃ l₃' x j₂' j₂ l₁ =
        ∑ x ∈ range (j₁ + j₁' + 1), (-1 : ℝ) ^ ((l₃ + l₃' + x) / 2) * ((x + 1 : ℕ) : ℝ) *
          sixJ j₁ j₁' x j₂' j₂ j₃ * sixJ l₃ l₃' x j₁' j₁ l₂ * sixJ l₃ l₃' x j₂' j₂ l₁ := by
    rw [eventually_constant_sum hT (n := j₂ + j₂' + 1) (by omega),
      eventually_constant_sum hT (n := j₁ + j₁' + 1) (by omega)]
  -- The pentagon for the spins `j₁, j₂, j₂', l₃'`, with the recoupling theorem on both sides.
  have h₆ : sixJ j₃ j₂' j₁' l₃' l₂ l₁ = sixJ j₁' j₂' j₃ l₁ l₂ l₃' :=
    (sixJ_cycle_columns j₃ j₂' j₁' l₃' l₂ l₁).trans <| sixJ_swap_columns j₂' j₁' j₃ l₂ l₁ l₃'
  have key : (-1 : ℝ) ^ ((j₃ + j₂' + l₃' + l₂) / 2) * Real.sqrt ((j₁' + 1) * (l₁ + 1)) *
        sixJ j₁' j₂' j₃ l₁ l₂ l₃' * ((-1) ^ ((j₁ + j₂ + l₁ + l₂) / 2) *
          Real.sqrt ((j₃ + 1) * (l₃ + 1)) * sixJ j₁ j₂ j₃ l₁ l₂ l₃) =
      (-1) ^ ((j₃ + j₂' + l₃' + l₂) / 2 + (j₁ + j₂ + l₁ + l₂) / 2) *
        (-1) ^ ((j₁ + j₂ + j₃ + j₁' + j₂' + l₁ + l₂) / 2) *
        (Real.sqrt ((j₁' + 1) * (l₁ + 1)) * Real.sqrt ((j₃ + 1) * (l₃ + 1))) *
        ∑ x ∈ range (j₁ + j₁' + 1), (-1 : ℝ) ^ ((l₃ + l₃' + x) / 2) * ((x + 1 : ℕ) : ℝ) *
          sixJ j₁ j₁' x j₂' j₂ j₃ * sixJ l₃ l₃' x j₁' j₁ l₂ * sixJ l₃ l₃' x j₂' j₂ l₁ := by
    have := recouplingCoefficient_pentagon j₁ j₂ j₂' l₃' j₃ j₁' l₁ l₃ l₂ (I := l₂) le_rfl le_rfl
    rwa [sum_congr rfl fun x _ ↦
        recouplingCoefficient_mul_recouplingCoefficient_mul_recouplingCoefficient j₁ j₂ j₃ l₁ l₂
          l₃ j₁' j₂' l₃' x,
      ← mul_sum, hsum, recouplingCoefficient_eq_sixJ _ _ _ _ _ _ le_rfl,
      recouplingCoefficient_eq_sixJ _ _ _ _ _ _ le_rfl, h₆] at this
  -- Cancel the common factor `±√((j₁' + 1)(l₁ + 1)) √((j₃ + 1)(l₃ + 1))` and the sign.
  have hs : (-1 : ℝ) ^ ((j₁ + j₂ + j₃ + j₁' + j₂' + l₁ + l₂) / 2) ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  have hsq := neg_one_pow_mul_neg_one_pow (α := ℝ) ((j₁ + j₂ + j₃ + j₁' + j₂' + l₁ + l₂) / 2)
  have h₀ : (-1 : ℝ) ^ ((j₃ + j₂' + l₃' + l₂) / 2 + (j₁ + j₂ + l₁ + l₂) / 2) *
      (Real.sqrt ((j₁' + 1) * (l₁ + 1)) * Real.sqrt ((j₃ + 1) * (l₃ + 1))) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (mul_ne_zero (Real.sqrt_pos.2 (by positivity)).ne' (Real.sqrt_pos.2 (by positivity)).ne')
  refine mul_left_cancel₀ (mul_ne_zero h₀ hs) ?_
  linear_combination key + (-1 : ℝ) ^ ((j₃ + j₂' + l₃' + l₂) / 2 + (j₁ + j₂ + l₁ + l₂) / 2) *
    (Real.sqrt ((j₁' + 1) * (l₁ + 1)) * Real.sqrt ((j₃ + 1) * (l₃ + 1))) *
    sixJ j₁ j₂ j₃ l₁ l₂ l₃ * sixJ j₁' j₂' j₃ l₁ l₂ l₃' * hsq

end TauCeti.SU2
