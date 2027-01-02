/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.ClebschGordan.Basic

/-!
# The 6-j symbol of `SU(2)` by Racah's formula

The 6-j symbol `{j₁ j₂ j₃; l₁ l₂ l₃}` of Wigner describes the recoupling of three angular
momenta. This file defines it by Racah's closed formula [Edmonds, (6.3.7)]; DLMF 34.4.2, together
with the recoupling coefficient of three spins written with four Clebsch–Gordan coefficients
[Edmonds, (6.1.4)], and proves the classical symmetries of the 6-j symbol and its value when one
entry vanishes.

## Conventions

As in `TauCeti.SU2.clebschGordan`, a spin `j = d / 2` is given by its double `d : ℕ`; the 6-j
symbol `TauCeti.SU2.sixJ a b c d e f` has the doubled spins
`(a, b, c, d, e, f) = 2(j₁, j₂, j₃, l₁, l₂, l₃)`. It is `0` unless the four triples
`(j₁ j₂ j₃)`, `(j₁ l₂ l₃)`, `(l₁ j₂ l₃)`, `(l₁ l₂ j₃)` are admissible.

## Main definitions

* `TauCeti.SU2.sixJTerm`: the summand of Racah's formula.
* `TauCeti.SU2.sixJ`: the 6-j symbol `{j₁ j₂ j₃; l₁ l₂ l₃}`.
* `TauCeti.SU2.recouplingCoefficient`: the recoupling coefficient
  `((j₁ j₂) j₁₂, j₃; J M | j₁, (j₂ j₃) j₂₃; J M)`, written in the product basis.

## Main results

* `TauCeti.SU2.sixJ_swap_columns`, `TauCeti.SU2.sixJ_cycle_columns`: the 6-j symbol is invariant
  under permutations of its columns [Edmonds, (6.2.4)].
* `TauCeti.SU2.sixJ_swap_rows`: it is invariant under the interchange of the upper and lower
  entries in two of its columns [Edmonds, (6.2.5)].
* `TauCeti.SU2.sixJ_zero`: `{j₁ j₂ j₃; 0 j₃ j₂} = (-1)^{j₁ + j₂ + j₃} / √((2j₂ + 1)(2j₃ + 1))`
  [Edmonds, (6.3.2)]; DLMF 34.5.1.
* `TauCeti.SU2.recouplingCoefficient_eq_zero_of_not_isTriad`: the selection rule of the
  recoupling coefficient.
* `TauCeti.SU2.racahSummand`, `TauCeti.SU2.ite_sixJTerm_eq_racahSummand`: a summand of Racah's
  form with seven bounds, of which the summand of the 6-j symbol is an instance, and its symmetries
  `TauCeti.SU2.racahSummand_swap`, `TauCeti.SU2.racahSummand_cycle` and
  `TauCeti.SU2.racahSummand_reverse` in the bounds, and `TauCeti.SU2.racahSummand_swap_lower` and
  `TauCeti.SU2.racahSummand_cycle_lower`, which move lower bounds only.
* `TauCeti.SU2.sum_sixJTerm_eq_sum_racahSummand`: Racah's sum for the 6-j symbol as a sum of
  `TauCeti.SU2.racahSummand`.
* `TauCeti.SU2.sixJ_eq_mul_sum_racahSummand`: the 6-j symbol as the product of its four triangle
  coefficients and a sum of `TauCeti.SU2.racahSummand`, without admissibility hypotheses, and
  `TauCeti.SU2.isTriad_of_racahSummand_ne_zero`: a nonzero summand forces admissibility.

## Implementation notes

Only the summation indices `z` up to the three upper bounds `(a + b + d + e) / 2`,
`(b + c + e + f) / 2` and `(c + a + f + d) / 2` contribute to Racah's sum. The first bound is the
range of the sum in `TauCeti.SU2.sixJ`, the other two are conditions of `TauCeti.SU2.sixJTerm`.
Imposing all three in the summand and summing over the range `z ≤ a + b + c + d + e + f`, which is
symmetric in the six entries, makes each symmetry a permutation of the four lower and of the
three upper bounds in every summand.

The definitions follow the prior formalization lean-SFVK of B. J. Braams
(<https://github.com/bjbraams/lean-SFVK>, Apache-2.0), file `SFVK/ClebschGordan/Basic/SixJ.lean`;
the proofs of the symmetries and of the special value, which there pass through the 6-j symbol of
lean-DLMF (<https://github.com/bjbraams/lean-DLMF>, `DLMF/WignerSymbols/SixJValues.lean` and
`DLMF/WignerSymbols/SixJCoordinates.lean`), are written here directly from Racah's formula.

## References

* [Edmonds] A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press,
  1957, §§6.1–6.3. Equation numbers and pages refer to the 1957 printing.
* NIST Digital Library of Mathematical Functions, §§34.4–34.5, <https://dlmf.nist.gov/34.4>.
-/

public section

noncomputable section

namespace TauCeti.SU2

open Finset

/-! ### Definitions -/

/-- The summand of Racah's formula for the 6-j symbol [Edmonds, (6.3.7)]; DLMF 34.4.2, at the
summation index `z`:
`(-1)^z (z + 1)! / ((z - α₁)! (z - α₂)! (z - α₃)! (z - α₄)! (β₁ - z)! (β₂ - z)! (β₃ - z)!)`, with
the triangle sums `α₁ = j₁ + j₂ + j₃`, `α₂ = j₁ + l₂ + l₃`, `α₃ = l₁ + j₂ + l₃`,
`α₄ = l₁ + l₂ + j₃` and the sums `β₁ = j₁ + j₂ + l₁ + l₂`, `β₂ = j₂ + j₃ + l₂ + l₃`,
`β₃ = j₃ + j₁ + l₃ + l₁`. It is `0` unless `α_r ≤ z ≤ β₂, β₃`; the bound `z ≤ β₁` is not checked
here but is the range of the sum in `TauCeti.SU2.sixJ`. -/
def sixJTerm (a b c d e f z : ℕ) : ℝ :=
  if (a + b + c) / 2 ≤ z ∧ (a + e + f) / 2 ≤ z ∧ (d + b + f) / 2 ≤ z ∧
      (d + e + c) / 2 ≤ z ∧ z ≤ (b + c + e + f) / 2 ∧ z ≤ (c + a + f + d) / 2 then
    (-1) ^ z * ((z + 1).factorial : ℝ) /
      (((z - (a + b + c) / 2).factorial * (z - (a + e + f) / 2).factorial *
        (z - (d + b + f) / 2).factorial * (z - (d + e + c) / 2).factorial *
        ((a + b + d + e) / 2 - z).factorial * ((b + c + e + f) / 2 - z).factorial *
        ((c + a + f + d) / 2 - z).factorial : ℕ) : ℝ)
  else 0

/-- **The 6-j symbol** `{j₁ j₂ j₃; l₁ l₂ l₃}` by Racah's formula [Edmonds, (6.3.7)];
DLMF 34.4.2, for the doubled spins `(a, b, c, d, e, f) = 2(j₁, j₂, j₃, l₁, l₂, l₃)`: the product
of the four triangle coefficients `Δ(j₁ j₂ j₃) Δ(j₁ l₂ l₃) Δ(l₁ j₂ l₃) Δ(l₁ l₂ j₃)` and the sum of
`TauCeti.SU2.sixJTerm` over `z ≤ j₁ + j₂ + l₁ + l₂`. It is `0` unless the four triples
`(j₁ j₂ j₃)`, `(j₁ l₂ l₃)`, `(l₁ j₂ l₃)`, `(l₁ l₂ j₃)` are admissible. -/
def sixJ (a b c d e f : ℕ) : ℝ :=
  if IsTriad a b c ∧ IsTriad a e f ∧ IsTriad d b f ∧ IsTriad d e c then
    triangleCoefficient a b c * triangleCoefficient a e f * triangleCoefficient d b f *
      triangleCoefficient d e c *
      ∑ z ∈ range ((a + b + d + e) / 2 + 1), sixJTerm a b c d e f z
  else 0

/-- **The recoupling coefficient** `((j₁ j₂) j₁₂, j₃; J M | j₁, (j₂ j₃) j₂₃; J M)` of three spins
[Edmonds, (6.1.4)], with `M = I - D / 2`: the inner product of the coupled vector in which `j₁`
and `j₂` are coupled first to `j₁₂` with the one in which `j₂` and `j₃` are coupled first to
`j₂₃`, both of total spin `J` and weight `M`, expanded in the product basis with four
Clebsch–Gordan coefficients. -/
def recouplingCoefficient (d₁ d₂ d₃ d₁₂ d₂₃ D I : ℕ) : ℝ :=
  ∑ i₁ ∈ range (d₁ + 1), ∑ i₂ ∈ range (d₂ + 1), ∑ i₃ ∈ range (d₃ + 1),
    ∑ i₁₂ ∈ range (d₁₂ + 1), ∑ i₂₃ ∈ range (d₂₃ + 1),
      clebschGordan d₁ d₂ d₁₂ i₁ i₂ i₁₂ * clebschGordan d₁₂ d₃ D i₁₂ i₃ I *
        clebschGordan d₂ d₃ d₂₃ i₂ i₃ i₂₃ * clebschGordan d₁ d₂₃ D i₁ i₂₃ I

/-- The summand of Racah's formula for the 6-j symbol, unfolded. -/
theorem sixJTerm_def (a b c d e f z : ℕ) :
    sixJTerm a b c d e f z =
      if (a + b + c) / 2 ≤ z ∧ (a + e + f) / 2 ≤ z ∧ (d + b + f) / 2 ≤ z ∧
          (d + e + c) / 2 ≤ z ∧ z ≤ (b + c + e + f) / 2 ∧ z ≤ (c + a + f + d) / 2 then
        (-1) ^ z * ((z + 1).factorial : ℝ) /
          (((z - (a + b + c) / 2).factorial * (z - (a + e + f) / 2).factorial *
            (z - (d + b + f) / 2).factorial * (z - (d + e + c) / 2).factorial *
            ((a + b + d + e) / 2 - z).factorial * ((b + c + e + f) / 2 - z).factorial *
            ((c + a + f + d) / 2 - z).factorial : ℕ) : ℝ)
      else 0 :=
  (rfl)

/-- The 6-j symbol, unfolded. -/
theorem sixJ_def (a b c d e f : ℕ) :
    sixJ a b c d e f =
      if IsTriad a b c ∧ IsTriad a e f ∧ IsTriad d b f ∧ IsTriad d e c then
        triangleCoefficient a b c * triangleCoefficient a e f * triangleCoefficient d b f *
          triangleCoefficient d e c *
          ∑ z ∈ range ((a + b + d + e) / 2 + 1), sixJTerm a b c d e f z
      else 0 :=
  (rfl)

/-- The recoupling coefficient, unfolded. -/
theorem recouplingCoefficient_def (d₁ d₂ d₃ d₁₂ d₂₃ D I : ℕ) :
    recouplingCoefficient d₁ d₂ d₃ d₁₂ d₂₃ D I =
      ∑ i₁ ∈ range (d₁ + 1), ∑ i₂ ∈ range (d₂ + 1), ∑ i₃ ∈ range (d₃ + 1),
        ∑ i₁₂ ∈ range (d₁₂ + 1), ∑ i₂₃ ∈ range (d₂₃ + 1),
          clebschGordan d₁ d₂ d₁₂ i₁ i₂ i₁₂ * clebschGordan d₁₂ d₃ D i₁₂ i₃ I *
            clebschGordan d₂ d₃ d₂₃ i₂ i₃ i₂₃ * clebschGordan d₁ d₂₃ D i₁ i₂₃ I :=
  (rfl)

/-- **Selection rule**: the 6-j symbol vanishes unless its four triples are admissible. -/
theorem sixJ_eq_zero_of_not_isTriad {a b c d e f : ℕ}
    (h : ¬(IsTriad a b c ∧ IsTriad a e f ∧ IsTriad d b f ∧ IsTriad d e c)) :
    sixJ a b c d e f = 0 :=
  ite_eq_right h

/-- **Selection rule**: the recoupling coefficient vanishes unless its four triples are
admissible. -/
theorem recouplingCoefficient_eq_zero_of_not_isTriad {a b c e f D I : ℕ}
    (h : ¬(IsTriad a b e ∧ IsTriad e c D ∧ IsTriad b c f ∧ IsTriad a f D)) :
    recouplingCoefficient a b c e f D I = 0 := by
  simp only [not_and_or] at h
  rcases h with h | h | h | h <;>
    simp [recouplingCoefficient_def, clebschGordan_eq_zero_of_not_isTriad h]

/-! ### Racah's sum over a symmetric range -/

/-- A summand of Racah's form with lower bounds `α₁, …, α₄` and upper bounds `β₁, β₂, β₃`:
`(-1)^z (z + 1)! / (Π_r (z - α_r)! Π_s (β_s - z)!)` when `α_r ≤ z ≤ β_s` for all `r`, `s`, and
`0` otherwise. -/
def racahSummand (α₁ α₂ α₃ α₄ β₁ β₂ β₃ z : ℕ) : ℝ :=
  if α₁ ≤ z ∧ α₂ ≤ z ∧ α₃ ≤ z ∧ α₄ ≤ z ∧ z ≤ β₁ ∧ z ≤ β₂ ∧ z ≤ β₃ then
    (-1) ^ z * ((z + 1).factorial : ℝ) /
      (((z - α₁).factorial * (z - α₂).factorial * (z - α₃).factorial * (z - α₄).factorial *
        (β₁ - z).factorial * (β₂ - z).factorial * (β₃ - z).factorial : ℕ) : ℝ)
  else 0

/-- A summand of Racah's form, unfolded. -/
theorem racahSummand_def (α₁ α₂ α₃ α₄ β₁ β₂ β₃ z : ℕ) :
    racahSummand α₁ α₂ α₃ α₄ β₁ β₂ β₃ z =
      if α₁ ≤ z ∧ α₂ ≤ z ∧ α₃ ≤ z ∧ α₄ ≤ z ∧ z ≤ β₁ ∧ z ≤ β₂ ∧ z ≤ β₃ then
        (-1) ^ z * ((z + 1).factorial : ℝ) /
          (((z - α₁).factorial * (z - α₂).factorial * (z - α₃).factorial * (z - α₄).factorial *
            (β₁ - z).factorial * (β₂ - z).factorial * (β₃ - z).factorial : ℕ) : ℝ)
      else 0 :=
  (rfl)

/-- `racahSummand` is invariant under the exchange of its second and third lower bounds together
with the exchange of its second and third upper bounds. -/
theorem racahSummand_swap (α₁ α₂ α₃ α₄ β₁ β₂ β₃ z : ℕ) :
    racahSummand α₁ α₃ α₂ α₄ β₁ β₃ β₂ z = racahSummand α₁ α₂ α₃ α₄ β₁ β₂ β₃ z := by
  unfold racahSummand
  refine if_congr ⟨fun ⟨h₁, h₃, h₂, h₄, h₅, h₇, h₆⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ ↦ ⟨h₁, h₃, h₂, h₄, h₅, h₇, h₆⟩⟩ ?_ rfl
  push_cast
  ring

/-- `racahSummand` is invariant under a cyclic permutation of its last three lower bounds together
with a cyclic permutation of its upper bounds. -/
theorem racahSummand_cycle (α₁ α₂ α₃ α₄ β₁ β₂ β₃ z : ℕ) :
    racahSummand α₁ α₃ α₄ α₂ β₂ β₃ β₁ z = racahSummand α₁ α₂ α₃ α₄ β₁ β₂ β₃ z := by
  unfold racahSummand
  refine if_congr ⟨fun ⟨h₁, h₃, h₄, h₂, h₆, h₇, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ ↦ ⟨h₁, h₃, h₄, h₂, h₆, h₇, h₅⟩⟩ ?_ rfl
  push_cast
  ring

/-- `racahSummand` is invariant under the reversal of its lower bounds. -/
theorem racahSummand_reverse (α₁ α₂ α₃ α₄ β₁ β₂ β₃ z : ℕ) :
    racahSummand α₄ α₃ α₂ α₁ β₁ β₂ β₃ z = racahSummand α₁ α₂ α₃ α₄ β₁ β₂ β₃ z := by
  unfold racahSummand
  refine if_congr ⟨fun ⟨h₄, h₃, h₂, h₁, h₅, h₆, h₇⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ ↦ ⟨h₄, h₃, h₂, h₁, h₅, h₆, h₇⟩⟩ ?_ rfl
  push_cast
  ring

/-- `racahSummand` is invariant under the exchange of its last two lower bounds. -/
theorem racahSummand_swap_lower (α₁ α₂ α₃ α₄ β₁ β₂ β₃ z : ℕ) :
    racahSummand α₁ α₂ α₄ α₃ β₁ β₂ β₃ z = racahSummand α₁ α₂ α₃ α₄ β₁ β₂ β₃ z := by
  unfold racahSummand
  refine if_congr ⟨fun ⟨h₁, h₂, h₄, h₃, h₅, h₆, h₇⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ ↦ ⟨h₁, h₂, h₄, h₃, h₅, h₆, h₇⟩⟩ ?_ rfl
  push_cast
  ring

/-- `racahSummand` is invariant under a cyclic permutation of its last three lower bounds. -/
theorem racahSummand_cycle_lower (α₁ α₂ α₃ α₄ β₁ β₂ β₃ z : ℕ) :
    racahSummand α₁ α₃ α₄ α₂ β₁ β₂ β₃ z = racahSummand α₁ α₂ α₃ α₄ β₁ β₂ β₃ z := by
  rw [racahSummand_swap, racahSummand_swap_lower, racahSummand_swap, racahSummand_swap_lower]

/-- Two sums of `racahSummand` over ranges agree when their lengths and their seven bounds agree;
used to identify bounds that are equal only up to reordering the entries of their sums. -/
private theorem sum_racahSummand_congr {n n' α₁ α₂ α₃ α₄ β₁ β₂ β₃ α₁' α₂' α₃' α₄' β₁' β₂' β₃' : ℕ}
    (hn : n = n') (h₁ : α₁ = α₁') (h₂ : α₂ = α₂') (h₃ : α₃ = α₃') (h₄ : α₄ = α₄')
    (h₅ : β₁ = β₁') (h₆ : β₂ = β₂') (h₇ : β₃ = β₃') :
    ∑ z ∈ range n, racahSummand α₁ α₂ α₃ α₄ β₁ β₂ β₃ z =
      ∑ z ∈ range n', racahSummand α₁' α₂' α₃' α₄' β₁' β₂' β₃' z := by
  subst_vars
  rfl

/-- Racah's summand for the 6-j symbol, with the bound `z ≤ (a + b + d + e) / 2` of the range of
its sum imposed, is a `racahSummand`. -/
theorem ite_sixJTerm_eq_racahSummand (a b c d e f z : ℕ) :
    (if z ≤ (a + b + d + e) / 2 then sixJTerm a b c d e f z else 0) =
      racahSummand ((a + b + c) / 2) ((a + e + f) / 2) ((d + b + f) / 2) ((d + e + c) / 2)
        ((a + b + d + e) / 2) ((b + c + e + f) / 2) ((c + a + f + d) / 2) z := by
  rw [sixJTerm, ← ite_and, racahSummand]
  exact if_congr ⟨fun ⟨h₅, h₁, h₂, h₃, h₄, h₆, h₇⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ ↦ ⟨h₅, h₁, h₂, h₃, h₄, h₆, h₇⟩⟩ rfl rfl

/-- Racah's sum for the 6-j symbol as a sum of `racahSummand` over the range
`z ≤ a + b + c + d + e + f`, which is symmetric in the six entries. -/
theorem sum_sixJTerm_eq_sum_racahSummand (a b c d e f : ℕ) :
    ∑ z ∈ range ((a + b + d + e) / 2 + 1), sixJTerm a b c d e f z =
      ∑ z ∈ range (a + b + c + d + e + f + 1),
        racahSummand ((a + b + c) / 2) ((a + e + f) / 2) ((d + b + f) / 2) ((d + e + c) / 2)
          ((a + b + d + e) / 2) ((b + c + e + f) / 2) ((c + a + f + d) / 2) z := by
  simp only [← ite_sixJTerm_eq_racahSummand]
  rw [← sum_subset (range_subset_range.2 (by omega : (a + b + d + e) / 2 + 1 ≤
    a + b + c + d + e + f + 1)) fun z _ hz ↦ ite_eq_right (by simpa [Nat.lt_succ_iff] using hz)]
  exact sum_congr rfl fun z hz ↦ (ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hz))).symm

/-- When the bounds are the four triangle sums `α_r` and the three sums `β_s` of four entries of a
6-j symbol, all of them integers, a nonzero `racahSummand` forces the four triples of the symbol
to be admissible. -/
theorem isTriad_of_racahSummand_ne_zero {a b c d e f α₁ α₂ α₃ α₄ β₁ β₂ β₃ z : ℕ}
    (hα₁ : a + b + c = 2 * α₁) (hα₂ : a + e + f = 2 * α₂) (hα₃ : d + b + f = 2 * α₃)
    (hα₄ : d + e + c = 2 * α₄) (hβ₁ : a + b + d + e = 2 * β₁) (hβ₂ : b + c + e + f = 2 * β₂)
    (hβ₃ : c + a + f + d = 2 * β₃) (hz : racahSummand α₁ α₂ α₃ α₄ β₁ β₂ β₃ z ≠ 0) :
    IsTriad a b c ∧ IsTriad a e f ∧ IsTriad d b f ∧ IsTriad d e c := by
  rw [racahSummand_def, ite_ne_right_iff] at hz
  obtain ⟨⟨_, _, _, _, _, _, _⟩, _⟩ := hz
  simp only [isTriad_iff_mod_two]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **Racah's formula in terms of the triangle sums** [Edmonds, (6.3.7)]: when the four triangle
sums `α_r` and the three sums `β_s` of four entries are integers, the 6-j symbol is the product of
its four triangle coefficients and the sum of `racahSummand α₁ α₂ α₃ α₄ β₁ β₂ β₃`, over any range
that contains the indices `z ≤ β₁`. No admissibility is assumed: if one of the four triples is
inadmissible, every summand vanishes. -/
theorem sixJ_eq_mul_sum_racahSummand {a b c d e f α₁ α₂ α₃ α₄ β₁ β₂ β₃ N : ℕ}
    (hα₁ : a + b + c = 2 * α₁) (hα₂ : a + e + f = 2 * α₂) (hα₃ : d + b + f = 2 * α₃)
    (hα₄ : d + e + c = 2 * α₄) (hβ₁ : a + b + d + e = 2 * β₁) (hβ₂ : b + c + e + f = 2 * β₂)
    (hβ₃ : c + a + f + d = 2 * β₃) (hN : β₁ < N) :
    sixJ a b c d e f =
      triangleCoefficient a b c * triangleCoefficient a e f * triangleCoefficient d b f *
        triangleCoefficient d e c * ∑ z ∈ range N, racahSummand α₁ α₂ α₃ α₄ β₁ β₂ β₃ z := by
  by_cases h : IsTriad a b c ∧ IsTriad a e f ∧ IsTriad d b f ∧ IsTriad d e c
  · rw [sixJ_def, ite_eq_left h]
    congr 1
    have hz (z : ℕ) : (if z ≤ β₁ then sixJTerm a b c d e f z else 0) =
        racahSummand α₁ α₂ α₃ α₄ β₁ β₂ β₃ z := by
      have := ite_sixJTerm_eq_racahSummand a b c d e f z
      simpa only [hα₁, hα₂, hα₃, hα₄, hβ₁, hβ₂, hβ₃, Nat.mul_div_cancel_left _ two_pos] using this
    rw [hβ₁, Nat.mul_div_cancel_left _ two_pos, ← sum_congr rfl fun z _ ↦ hz z, ← sum_filter]
    exact sum_congr (by ext z; simp only [mem_filter, mem_range]; omega) fun _ _ ↦ rfl
  · rw [sixJ_eq_zero_of_not_isTriad h, sum_eq_zero, mul_zero]
    exact fun z _ ↦ by_contra fun hz ↦
      h (isTriad_of_racahSummand_ne_zero hα₁ hα₂ hα₃ hα₄ hβ₁ hβ₂ hβ₃ hz)

/-! ### Symmetries -/

/-- **Exchange of two columns** [Edmonds, (6.2.4)]; DLMF 34.5.8:
`{j₁ j₂ j₃; l₁ l₂ l₃} = {j₂ j₁ j₃; l₂ l₁ l₃}`. -/
theorem sixJ_swap_columns (a b c d e f : ℕ) : sixJ a b c d e f = sixJ b a c e d f := by
  rw [sixJ_def, sixJ_def, sum_sixJTerm_eq_sum_racahSummand, sum_sixJTerm_eq_sum_racahSummand]
  refine if_congr ?_ ?_ rfl
  · rw [isTriad_comm b a, isTriad_comm b d, isTriad_comm e a, isTriad_comm e d]
    tauto
  · rw [triangleCoefficient_comm b a, triangleCoefficient_comm b d, triangleCoefficient_comm e a,
      triangleCoefficient_comm e d]
    -- Permute the bounds of the right-hand sum into the order of the left-hand one; they then
    -- agree up to reordering the entries of each bound.
    conv_rhs => rw [sum_congr rfl fun z _ ↦ racahSummand_swap ..]
    rw [sum_racahSummand_congr (n' := a + b + c + d + e + f + 1) (by omega)
      (show (b + a + c) / 2 = (a + b + c) / 2 by omega)
      (show (e + a + f) / 2 = (a + e + f) / 2 by omega)
      (show (b + d + f) / 2 = (d + b + f) / 2 by omega)
      (show (e + d + c) / 2 = (d + e + c) / 2 by omega)
      (show (b + a + e + d) / 2 = (a + b + d + e) / 2 by omega)
      (show (c + b + f + e) / 2 = (b + c + e + f) / 2 by omega)
      (show (a + c + d + f) / 2 = (c + a + f + d) / 2 by omega)]
    ring

/-- **Cyclic permutation of the columns** [Edmonds, (6.2.4)]:
`{j₁ j₂ j₃; l₁ l₂ l₃} = {j₂ j₃ j₁; l₂ l₃ l₁}`. -/
theorem sixJ_cycle_columns (a b c d e f : ℕ) : sixJ a b c d e f = sixJ b c a e f d := by
  rw [sixJ_def, sixJ_def, sum_sixJTerm_eq_sum_racahSummand, sum_sixJTerm_eq_sum_racahSummand]
  refine if_congr ?_ ?_ rfl
  · rw [← isTriad_rotate a b c, ← isTriad_rotate d b f, ← isTriad_rotate d e c,
      ← isTriad_rotate a e f]
    tauto
  · rw [← triangleCoefficient_rotate a b c, ← triangleCoefficient_rotate d b f,
      ← triangleCoefficient_rotate d e c, ← triangleCoefficient_rotate a e f]
    -- Permute the bounds of the right-hand sum into the order of the left-hand one; they then
    -- agree up to reordering the entries of each bound.
    conv_rhs => rw [sum_congr rfl fun z _ ↦ racahSummand_cycle ..]
    rw [sum_racahSummand_congr (n' := a + b + c + d + e + f + 1) (by omega)
      (show (b + c + a) / 2 = (a + b + c) / 2 by omega)
      (show (e + f + a) / 2 = (a + e + f) / 2 by omega)
      (show (b + f + d) / 2 = (d + b + f) / 2 by omega)
      (show (e + c + d) / 2 = (d + e + c) / 2 by omega) rfl rfl rfl]
    ring

/-- **Interchange of upper and lower entries in two columns** [Edmonds, (6.2.5)]; DLMF 34.5.8:
`{j₁ j₂ j₃; l₁ l₂ l₃} = {l₁ l₂ j₃; j₁ j₂ l₃}`. -/
theorem sixJ_swap_rows (a b c d e f : ℕ) : sixJ a b c d e f = sixJ d e c a b f := by
  rw [sixJ_def, sixJ_def, sum_sixJTerm_eq_sum_racahSummand, sum_sixJTerm_eq_sum_racahSummand]
  refine if_congr (by tauto) ?_ rfl
  -- Reverse the lower bounds of the right-hand sum into the order of the left-hand one; the
  -- upper bounds then agree up to reordering their entries.
  conv_rhs => rw [sum_congr rfl fun z _ ↦ racahSummand_reverse ..]
  rw [sum_racahSummand_congr (n' := a + b + c + d + e + f + 1) (by omega) rfl rfl rfl rfl
    (show (d + e + a + b) / 2 = (a + b + d + e) / 2 by omega)
    (show (e + c + b + f) / 2 = (b + c + e + f) / 2 by omega)
    (show (c + d + f + a) / 2 = (c + a + f + d) / 2 by omega)]
  ring

/-! ### A vanishing entry -/

/-- With a zero entry, the lower and upper bounds force Racah's sum to have a single term. -/
private theorem sum_sixJTerm_zero (a b c : ℕ) :
    ∑ z ∈ range ((a + b + 0 + c) / 2 + 1), sixJTerm a b c 0 c b z =
      sixJTerm a b c 0 c b ((a + b + c) / 2) := by
  apply sum_eq_single
  · intro z _ hne
    rw [sixJTerm_def]
    exact ite_eq_right (by omega)
  · intro hz
    exact absurd (mem_range.2 (by omega)) hz

/-- **A vanishing entry** [Edmonds, (6.3.2)]; DLMF 34.5.1:
`{j₁ j₂ j₃; 0 j₃ j₂} = (-1)^{j₁ + j₂ + j₃} / √((2j₂ + 1)(2j₃ + 1))` for an admissible triple
`(j₁ j₂ j₃)`. -/
theorem sixJ_zero {a b c : ℕ} (h : IsTriad a b c) :
    sixJ a b c 0 c b = (-1) ^ ((a + b + c) / 2) / Real.sqrt ((b + 1) * (c + 1)) := by
  obtain ⟨x, y, w, rfl, rfl, rfl⟩ : ∃ x y w, a = y + w ∧ b = x + w ∧ c = x + y := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := isTriad_iff.1 h
    rw [Nat.even_iff] at h₄
    exact ⟨(b + c - a) / 2, (a + c - b) / 2, (a + b - c) / 2, by omega, by omega, by omega⟩
  have hs : (y + w + (x + w) + (x + y)) / 2 = x + y + w := by omega
  -- Evaluate the sole summand in the triangle-difference coordinates.
  have ht : sixJTerm (y + w) (x + w) (x + y) 0 (x + y) (x + w) (x + y + w) =
      (-1) ^ (x + y + w) * ((x + y + w + 1).factorial : ℝ) /
        ((y.factorial * w.factorial * x.factorial : ℕ) : ℝ) := by
    rw [sixJTerm_def, ite_eq_left (by omega)]
    calc
      _ = (-1) ^ (x + y + w) * ((x + y + w + 1).factorial : ℝ) /
          ((Nat.factorial 0 * Nat.factorial 0 * y.factorial * w.factorial *
            Nat.factorial 0 * x.factorial * Nat.factorial 0 : ℕ) : ℝ) := by
        congr <;> omega
      _ = _ := by simp only [Nat.factorial_zero, one_mul, mul_one]
  -- The two equal triangle coefficients cancel the factorials of that summand.
  rw [sixJ_def, ite_eq_left ⟨h, by simp only [isTriad_iff, Nat.even_iff]; omega,
    isTriad_zero_left.2 rfl, isTriad_zero_left.2 rfl⟩, triangleCoefficient_zero_left,
    triangleCoefficient_zero_left, triangleCoefficient_swap_right (y + w) (x + y),
    sum_sixJTerm_zero, hs, ht]
  have hsq : triangleCoefficient (y + w) (x + w) (x + y) ^ 2 =
      ((w.factorial * y.factorial * x.factorial : ℕ) : ℝ) /
        ((x + y + w + 1).factorial : ℝ) := by
    rw [sq_triangleCoefficient]
    congr <;> omega
  rw [← sq, hsq, Real.sqrt_mul (by positivity)]
  push_cast
  field_simp

end TauCeti.SU2
