/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.ClebschGordan.SixJ.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Finset.SumComm
import TauCeti.Algebra.Ring.Parity
import TauCeti.RepresentationTheory.SU2.ClebschGordan.Ladder
import TauCeti.RepresentationTheory.SU2.ClebschGordan.Orthogonality
import TauCeti.RepresentationTheory.SU2.ClebschGordan.Recursion
import TauCeti.RepresentationTheory.SU2.ClebschGordan.Symmetry

/-!
# Three coupled spins

The recoupling coefficient `((j₁ j₂) j₁₂, j₃; J M | j₁, (j₂ j₃) j₂₃; J M)`
(`TauCeti.SU2.recouplingCoefficient`) is the inner product of two coupled vectors of three spins,
written in the product basis `e_{m₁} ⊗ e_{m₂} ⊗ e_{m₃}` with Clebsch–Gordan coefficients. This file
transports the raising and lowering recursions of the Clebsch–Gordan coefficients to these
three-spin vectors and draws four consequences, without the representation theory of `SU(2)`:

* `TauCeti.SU2.recouplingCoefficient_eq_of_le`: the recoupling coefficient does not depend on `M`
  [Edmonds, §6.1];
* `TauCeti.SU2.recouplingCoefficient_swap_rows`: the row symmetry
  `((j₁ j₂) j₁₂, j₃; J M | j₁, (j₂ j₃) j₂₃; J M) = ((j₃ J) j₁₂, j₁; j₂ M' | j₃, (J j₁) j₂₃; j₂ M')`,
  the counterpart of `TauCeti.SU2.sixJ_swap_rows`;
* `TauCeti.SU2.sum_coupledLeftCoeff_mul_coupledRightCoeff`,
  `TauCeti.SU2.sum_clebschGordan_mul_coupledRightCoeff`,
  `TauCeti.SU2.sum_clebschGordan_mul_coupledLeftCoeff`: the left and right coupled vectors of
  different total spins or weights are orthogonal, so the right coupled vector, projected onto the
  coupled spin `j₁₂` of its first two factors, is the recoupling coefficient times
  `(j₁₂ m₁₂ j₃ m₃ | J M)`, and the left coupled vector, projected onto the coupled spin `j₂₃` of
  its last two factors, is the recoupling coefficient times `(j₁ m₁ j₂₃ m₂₃ | J M)` (the
  recoupling theorem in the product basis) [Edmonds, §6.1];
* `TauCeti.SU2.sum_recouplingCoefficient_mul_recouplingCoefficient`,
  `TauCeti.SU2.sum_recouplingCoefficient_mul_recouplingCoefficient_right`: the recoupling matrix,
  with rows `j₁₂` and columns `j₂₃`, is orthogonal [Edmonds, §6.1]. Through the recoupling theorem
  this is the orthogonality of the 6-j symbols.

## Main definitions

* `TauCeti.SU2.coupledLeftCoeff`, `TauCeti.SU2.coupledRightCoeff`: the coefficients of the coupled
  vectors `|(j₁ j₂) j₁₂, j₃; J M⟩` and `|j₁, (j₂ j₃) j₂₃; J M⟩` in the product basis.

## Main results

* `TauCeti.SU2.recouplingCoefficient_eq_sum`: the recoupling coefficient is the inner product of
  the two coupled vectors.
* `TauCeti.SU2.coupledRightCoeff_eq_coupledLeftCoeff`,
  `TauCeti.SU2.coupledLeftCoeff_eq_coupledRightCoeff`, `TauCeti.SU2.recouplingCoefficient_reverse`:
  reversing the spins `(j₁, j₂, j₃)` exchanges the two coupled vectors, up to a sign, and leaves the
  recoupling coefficient unchanged.
* `TauCeti.SU2.coupledLeftCoeff_swap`, `TauCeti.SU2.coupledRightCoeff_swap`,
  `TauCeti.SU2.coupledLeftCoeff_eq_coupledRightCoeff_swap`,
  `TauCeti.SU2.coupledRightCoeff_eq_coupledLeftCoeff_swap`: exchanging the two spins of an inner
  coupling changes a coupled vector by a sign; exchanging the two factors of the outer coupling
  turns a left coupled vector into a right one, and a right one into a left one, up to a sign.
* `TauCeti.SU2.coupledLeftCoeff_raising`, `TauCeti.SU2.coupledRightCoeff_raising`,
  `TauCeti.SU2.coupledLeftCoeff_lowering`, `TauCeti.SU2.coupledRightCoeff_lowering`: raising and
  lowering act on the coupled vectors as on the standard basis vector `e_M` of spin `J`.
* `TauCeti.SU2.sum_coupledLeftCoeff_mul_coupledLeftCoeff`,
  `TauCeti.SU2.sum_coupledRightCoeff_mul_coupledRightCoeff`: the left and the right coupled vectors
  of admissible couplings are orthonormal.
* `TauCeti.SU2.sum_recouplingCoefficient_mul_coupledLeftCoeff`,
  `TauCeti.SU2.sum_recouplingCoefficient_mul_coupledRightCoeff`: the recoupling coefficients
  express each kind of coupled vector in the other.
* `TauCeti.SU2.coupledLeftCoeff_eq_zero_of_not_isTriad`,
  `TauCeti.SU2.coupledLeftCoeff_eq_zero_of_ne`, `TauCeti.SU2.coupledLeftCoeff_eq_zero_of_lt`,
  `TauCeti.SU2.coupledLeftCoeff_eq_zero_of_top_lt` and their counterparts for `coupledRightCoeff`:
  the selection rules and the ranges of the coefficients.

## Implementation notes

Raising and lowering are written with truncated indices, `√(p (d + 1 - p)) F(p - 1)` for raising,
so that the factor `0` stands in front of an index that would leave the range; summation by parts
on the box `[0, 2j₁] × [0, 2j₂] × [0, 2j₃]` (`TauCeti.SU2.sum_mul_lowering_eq_sum_raising_mul`)
then needs no boundary cases.

The independence of `M` is proved by descending from `M = J` with the lowering operator and its
adjoint. The row symmetry is proved by averaging over `M` with the weight `2J + 1`, reflecting the
magnetic numbers, and applying the symmetries of the Clebsch–Gordan coefficients termwise.

The adjointness of raising and lowering (`TauCeti.SU2.mul_sum_mul_eq_of_raising_of_lowering`)
also gives the orthogonality of coupled vectors of total spins `J ≠ J'` at a common weight `M`:
raising and lowering act on them with the factors `(J - M)(J + M + 1)` and
`(J' - M)(J' + M + 1)`, which differ. The projection onto the coupled spin `j₁₂` then follows by
expanding in the coupled basis of `j₁₂ ⊗ j₃` with the completeness of the Clebsch–Gordan
coefficients (`TauCeti.SU2.sum_clebschGordan_mul_clebschGordan_right`); the projection of the left
coupled vector onto `j₂₃` is the same statement for the reversed spins `(j₃, j₂, j₁)`.
Expanding in the same way in `(m₁, m₂)` with the completeness of the coefficients of `j₁ ⊗ j₂`
writes the right coupled vector in the left coupled vectors; pairing this expansion with a second
right coupled vector turns the orthonormality of the right coupled vectors into the orthogonality
of the columns of the recoupling matrix. The statements for left coupled vectors and for the rows
are the same statements for the reversed spins.

## Prior formalizations

The statement of `TauCeti.SU2.recouplingCoefficient_eq_of_le` follows the prior formalization
lean-SFVK of B. J. Braams (<https://github.com/bjbraams/lean-SFVK>, Apache-2.0), commit `2a512fe`,
file `SFVK/ClebschGordan/Coupling.lean`, where it is stated, under admissibility, without proof.

## References

* [Edmonds] A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press,
  1957, §§3.5, 6.1–6.2.
-/

public section

namespace TauCeti.SU2

open Finset

/-! ### The coupled vectors of three spins -/

/-- The coefficient of `e_p ⊗ e_q ⊗ e_r` in the coupled vector `|(j₁ j₂) j₁₂, j₃; J M⟩`, for the
doubled spins `(a, b, c, e, D) = 2(j₁, j₂, j₃, j₁₂, J)` and `M = I - J`. -/
noncomputable def coupledLeftCoeff (a b c e D I p q r : ℕ) : ℝ :=
  ∑ k ∈ range (e + 1), clebschGordan a b e p q k * clebschGordan e c D k r I

/-- The coefficient of `e_p ⊗ e_q ⊗ e_r` in the coupled vector `|j₁, (j₂ j₃) j₂₃; J M⟩`. -/
noncomputable def coupledRightCoeff (a b c f D I p q r : ℕ) : ℝ :=
  ∑ l ∈ range (f + 1), clebschGordan b c f q r l * clebschGordan a f D p l I

/-- The coefficient of the left coupled vector, unfolded. -/
theorem coupledLeftCoeff_def (a b c e D I p q r : ℕ) :
    coupledLeftCoeff a b c e D I p q r =
      ∑ k ∈ range (e + 1), clebschGordan a b e p q k * clebschGordan e c D k r I :=
  (rfl)

/-- The coefficient of the right coupled vector, unfolded. -/
theorem coupledRightCoeff_def (a b c f D I p q r : ℕ) :
    coupledRightCoeff a b c f D I p q r =
      ∑ l ∈ range (f + 1), clebschGordan b c f q r l * clebschGordan a f D p l I :=
  (rfl)

/-- **Selection rule**: the coefficients of the left coupled vector vanish unless its two triples
are admissible. -/
theorem coupledLeftCoeff_eq_zero_of_not_isTriad {a b c e D I p q r : ℕ}
    (h : ¬(IsTriad a b e ∧ IsTriad e c D)) : coupledLeftCoeff a b c e D I p q r = 0 := by
  rcases not_and_or.1 h with h | h <;>
    simp [coupledLeftCoeff_def, clebschGordan_eq_zero_of_not_isTriad h]

/-- **Selection rule**: the coefficients of the right coupled vector vanish unless its two triples
are admissible. -/
theorem coupledRightCoeff_eq_zero_of_not_isTriad {a b c f D I p q r : ℕ}
    (h : ¬(IsTriad b c f ∧ IsTriad a f D)) : coupledRightCoeff a b c f D I p q r = 0 := by
  rcases not_and_or.1 h with h | h <;>
    simp [coupledRightCoeff_def, clebschGordan_eq_zero_of_not_isTriad h]

/-- **Selection rule**: the coefficients of the left coupled vector vanish unless
`M = m₁ + m₂ + m₃`. -/
theorem coupledLeftCoeff_eq_zero_of_ne {a b c e D I p q r : ℕ}
    (h : 2 * I + a + b + c ≠ 2 * p + 2 * q + 2 * r + D) :
    coupledLeftCoeff a b c e D I p q r = 0 := by
  refine sum_eq_zero fun k _ ↦ ?_
  by_cases hk : 2 * k + a + b = 2 * p + 2 * q + e
  · rw [clebschGordan_eq_zero_of_ne (show 2 * I + e + c ≠ 2 * k + 2 * r + D by omega), mul_zero]
  · rw [clebschGordan_eq_zero_of_ne hk, zero_mul]

/-- **Selection rule**: the coefficients of the right coupled vector vanish unless
`M = m₁ + m₂ + m₃`. -/
theorem coupledRightCoeff_eq_zero_of_ne {a b c f D I p q r : ℕ}
    (h : 2 * I + a + b + c ≠ 2 * p + 2 * q + 2 * r + D) :
    coupledRightCoeff a b c f D I p q r = 0 := by
  refine sum_eq_zero fun l _ ↦ ?_
  by_cases hl : 2 * l + b + c = 2 * q + 2 * r + f
  · rw [clebschGordan_eq_zero_of_ne (show 2 * I + a + f ≠ 2 * p + 2 * l + D by omega), mul_zero]
  · rw [clebschGordan_eq_zero_of_ne hl, zero_mul]

/-- The coefficients of the left coupled vector vanish outside the ranges of the magnetic
indices. -/
theorem coupledLeftCoeff_eq_zero_of_lt {a b c e D I p q r : ℕ} (h : a < p ∨ b < q ∨ c < r) :
    coupledLeftCoeff a b c e D I p q r = 0 := by
  refine sum_eq_zero fun k _ ↦ ?_
  rcases h with h | h | h
  · rw [clebschGordan_eq_zero_of_lt_left h, zero_mul]
  · rw [clebschGordan_eq_zero_of_lt_right h, zero_mul]
  · rw [clebschGordan_eq_zero_of_lt_right h, mul_zero]

/-- The coefficients of the right coupled vector vanish outside the ranges of the magnetic
indices. -/
theorem coupledRightCoeff_eq_zero_of_lt {a b c f D I p q r : ℕ} (h : a < p ∨ b < q ∨ c < r) :
    coupledRightCoeff a b c f D I p q r = 0 := by
  refine sum_eq_zero fun l _ ↦ ?_
  rcases h with h | h | h
  · rw [clebschGordan_eq_zero_of_lt_left h, mul_zero]
  · rw [clebschGordan_eq_zero_of_lt_left h, zero_mul]
  · rw [clebschGordan_eq_zero_of_lt_right h, zero_mul]

/-- The coefficients of the left coupled vector vanish for `M > J`. -/
theorem coupledLeftCoeff_eq_zero_of_top_lt {a b c e D I : ℕ} (h : D < I) (p q r : ℕ) :
    coupledLeftCoeff a b c e D I p q r = 0 :=
  sum_eq_zero fun _ _ ↦ by rw [clebschGordan_eq_zero_of_lt h, mul_zero]

/-- The coefficients of the right coupled vector vanish for `M > J`. -/
theorem coupledRightCoeff_eq_zero_of_top_lt {a b c f D I : ℕ} (h : D < I) (p q r : ℕ) :
    coupledRightCoeff a b c f D I p q r = 0 :=
  sum_eq_zero fun _ _ ↦ by rw [clebschGordan_eq_zero_of_lt h, mul_zero]

/-- The recoupling coefficient is the inner product of the two coupled vectors. -/
theorem recouplingCoefficient_eq_sum (a b c e f D I : ℕ) :
    recouplingCoefficient a b c e f D I =
      ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1),
        coupledLeftCoeff a b c e D I p q r * coupledRightCoeff a b c f D I p q r := by
  rw [recouplingCoefficient_def]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ sum_congr rfl fun r _ ↦ ?_
  rw [coupledLeftCoeff, coupledRightCoeff, sum_mul_sum]
  exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by ring

/-- The right coupled vector is the left coupled vector of the reversed spins `(j₃, j₂, j₁)`, up to
a sign. -/
theorem coupledRightCoeff_eq_coupledLeftCoeff (a b c f D I p q r : ℕ) :
    coupledRightCoeff a b c f D I p q r =
      (-1) ^ ((b + c - f) / 2 + (a + f - D) / 2) * coupledLeftCoeff c b a f D I r q p := by
  rw [coupledRightCoeff, coupledLeftCoeff, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [clebschGordan_swap b c, clebschGordan_swap a f, pow_add]
  ring

/-- The left coupled vector is the right coupled vector of the reversed spins `(j₃, j₂, j₁)`, up to
a sign. -/
theorem coupledLeftCoeff_eq_coupledRightCoeff (a b c e D I p q r : ℕ) :
    coupledLeftCoeff a b c e D I p q r =
      (-1) ^ ((b + a - e) / 2 + (c + e - D) / 2) * coupledRightCoeff c b a e D I r q p := by
  rw [coupledRightCoeff_eq_coupledLeftCoeff, neg_one_pow_mul_neg_one_pow_mul]

/-- **Exchange of the first two spins** in the left coupled vector:
`|(j₁ j₂) j₁₂, j₃; J M⟩` is `(-1)^{j₁ + j₂ - j₁₂}` times `|(j₂ j₁) j₁₂, j₃; J M⟩`, with the first
two product indices exchanged. -/
theorem coupledLeftCoeff_swap (a b c e D I p q r : ℕ) :
    coupledLeftCoeff a b c e D I p q r =
      (-1) ^ ((a + b - e) / 2) * coupledLeftCoeff b a c e D I q p r := by
  simp only [coupledLeftCoeff_def, mul_sum]
  exact sum_congr rfl fun k _ ↦ by rw [clebschGordan_swap a b e]; ring

/-- **Exchange in the outer coupling**: the left coupled vector `|(j₁ j₂) j₁₂, j₃; J M⟩` is
`(-1)^{j₁₂ + j₃ - J}` times the right coupled vector `|j₃, (j₁ j₂) j₁₂; J M⟩` of the spins
`(j₃, j₁, j₂)`, with the product indices permuted accordingly. -/
theorem coupledLeftCoeff_eq_coupledRightCoeff_swap (a b c e D I p q r : ℕ) :
    coupledLeftCoeff a b c e D I p q r =
      (-1) ^ ((e + c - D) / 2) * coupledRightCoeff c a b e D I r p q := by
  simp only [coupledLeftCoeff_def, coupledRightCoeff_def, mul_sum]
  exact sum_congr rfl fun k _ ↦ by rw [clebschGordan_swap e c D]; ring

/-- **Exchange in the outer coupling**: the right coupled vector `|j₁, (j₂ j₃) j₂₃; J M⟩` is
`(-1)^{j₁ + j₂₃ - J}` times the left coupled vector `|(j₂ j₃) j₂₃, j₁; J M⟩` of the spins
`(j₂, j₃, j₁)`, with the product indices permuted accordingly. -/
theorem coupledRightCoeff_eq_coupledLeftCoeff_swap (a b c f D I p q r : ℕ) :
    coupledRightCoeff a b c f D I p q r =
      (-1) ^ ((a + f - D) / 2) * coupledLeftCoeff b c a f D I q r p := by
  simp only [coupledLeftCoeff_def, coupledRightCoeff_def, mul_sum]
  exact sum_congr rfl fun l _ ↦ by rw [clebschGordan_swap a f D]; ring

/-- **Exchange of the last two spins** in the right coupled vector:
`|j₁, (j₂ j₃) j₂₃; J M⟩` is `(-1)^{j₂ + j₃ - j₂₃}` times `|j₁, (j₃ j₂) j₂₃; J M⟩`, with the last
two product indices exchanged. -/
theorem coupledRightCoeff_swap (a b c f D I p q r : ℕ) :
    coupledRightCoeff a b c f D I p q r =
      (-1) ^ ((b + c - f) / 2) * coupledRightCoeff a c b f D I p r q := by
  simp only [coupledRightCoeff_def, mul_sum]
  exact sum_congr rfl fun l _ ↦ by rw [clebschGordan_swap b c f]; ring

/-- **Reversal of the three spins**:
`((j₁ j₂) j₁₂, j₃; J M | j₁, (j₂ j₃) j₂₃; J M) = ((j₃ j₂) j₂₃, j₁; J M | j₃, (j₂ j₁) j₁₂; J M)`,
the counterpart of the symmetry `{j₁ j₂ j₁₂; j₃ J j₂₃} = {j₃ j₂ j₂₃; j₁ J j₁₂}` of the 6-j symbol.
-/
theorem recouplingCoefficient_reverse (a b c e f D I : ℕ) :
    recouplingCoefficient a b c e f D I = recouplingCoefficient c b a f e D I := by
  by_cases h : IsTriad a b e ∧ IsTriad e c D ∧ IsTriad b c f ∧ IsTriad a f D
  swap
  · rw [recouplingCoefficient_eq_zero_of_not_isTriad h,
      recouplingCoefficient_eq_zero_of_not_isTriad fun h' ↦ h
        ⟨(isTriad_comm _ _ _).1 h'.2.2.1, (isTriad_comm _ _ _).1 h'.2.2.2,
          (isTriad_comm _ _ _).1 h'.1, (isTriad_comm _ _ _).1 h'.2.1⟩]
  have l₁ := isTriad_iff_mod_two.1 h.1
  have l₂ := isTriad_iff_mod_two.1 h.2.1
  have l₃ := isTriad_iff_mod_two.1 h.2.2.1
  have l₄ := isTriad_iff_mod_two.1 h.2.2.2
  -- The two coupled vectors carry the same sign under reversal.
  have hs : (-1 : ℝ) ^ ((b + c - f) / 2 + (a + f - D) / 2) =
      (-1) ^ ((b + a - e) / 2 + (c + e - D) / 2) :=
    neg_one_pow_congr (by simp only [Nat.even_iff]; omega)
  rw [recouplingCoefficient_eq_sum, recouplingCoefficient_eq_sum, sum_comm_cycle]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ ↦ sum_congr rfl fun p _ ↦ ?_
  rw [coupledRightCoeff_eq_coupledLeftCoeff a b c f, coupledRightCoeff_eq_coupledLeftCoeff c b a e,
    hs]
  ring

/-- Raising the left coupled vector: `J₊ |(j₁ j₂) j₁₂, j₃; J M⟩` in coefficients. -/
theorem coupledLeftCoeff_raising (a b c e D I p q r : ℕ) :
    Real.sqrt ((p * (a + 1 - p) : ℕ) : ℝ) * coupledLeftCoeff a b c e D I (p - 1) q r +
        Real.sqrt ((q * (b + 1 - q) : ℕ) : ℝ) * coupledLeftCoeff a b c e D I p (q - 1) r +
        Real.sqrt ((r * (c + 1 - r) : ℕ) : ℝ) * coupledLeftCoeff a b c e D I p q (r - 1) =
      Real.sqrt (((I + 1) * (D - I) : ℕ) : ℝ) * coupledLeftCoeff a b c e D (I + 1) p q r := by
  simp only [coupledLeftCoeff, mul_sum]
  have hk : ∀ k, clebschGordan a b e p q k *
      (Real.sqrt (((I + 1) * (D - I) : ℕ) : ℝ) * clebschGordan e c D k r (I + 1)) =
        Real.sqrt ((k * (e + 1 - k) : ℕ) : ℝ) * clebschGordan e c D (k - 1) r I *
            clebschGordan a b e p q k +
          Real.sqrt ((r * (c + 1 - r) : ℕ) : ℝ) *
            (clebschGordan a b e p q k * clebschGordan e c D k (r - 1) I) := fun k ↦ by
    rw [clebschGordan_raising_truncated]
    ring
  simp only [mul_left_comm (Real.sqrt (((I + 1) * (D - I) : ℕ) : ℝ)), hk, sum_add_distrib]
  rw [← sum_mul_sqrt_mul_succ e (fun k ↦ clebschGordan e c D k r I)
    (fun k ↦ clebschGordan a b e p q k)]
  simp only [clebschGordan_raising_truncated, mul_add, sum_add_distrib]
  rw [add_left_inj]
  congr 1 <;> exact sum_congr rfl fun k _ ↦ by ring

/-- Raising the right coupled vector: `J₊ |j₁, (j₂ j₃) j₂₃; J M⟩` in coefficients. -/
theorem coupledRightCoeff_raising (a b c f D I p q r : ℕ) :
    Real.sqrt ((p * (a + 1 - p) : ℕ) : ℝ) * coupledRightCoeff a b c f D I (p - 1) q r +
        Real.sqrt ((q * (b + 1 - q) : ℕ) : ℝ) * coupledRightCoeff a b c f D I p (q - 1) r +
        Real.sqrt ((r * (c + 1 - r) : ℕ) : ℝ) * coupledRightCoeff a b c f D I p q (r - 1) =
      Real.sqrt (((I + 1) * (D - I) : ℕ) : ℝ) * coupledRightCoeff a b c f D (I + 1) p q r := by
  simp only [coupledRightCoeff_eq_coupledLeftCoeff]
  linear_combination (-1 : ℝ) ^ ((b + c - f) / 2 + (a + f - D) / 2) *
    coupledLeftCoeff_raising c b a f D I r q p

/-- Lowering the left coupled vector: `J₋ |(j₁ j₂) j₁₂, j₃; J M⟩` in coefficients. -/
theorem coupledLeftCoeff_lowering (a b c e D I p q r : ℕ) :
    Real.sqrt (((p + 1) * (a - p) : ℕ) : ℝ) * coupledLeftCoeff a b c e D (I + 1) (p + 1) q r +
        Real.sqrt (((q + 1) * (b - q) : ℕ) : ℝ) * coupledLeftCoeff a b c e D (I + 1) p (q + 1) r +
        Real.sqrt (((r + 1) * (c - r) : ℕ) : ℝ) * coupledLeftCoeff a b c e D (I + 1) p q (r + 1) =
      Real.sqrt (((I + 1) * (D - I) : ℕ) : ℝ) * coupledLeftCoeff a b c e D I p q r := by
  simp only [coupledLeftCoeff, mul_sum]
  have hk : ∀ k, Real.sqrt (((I + 1) * (D - I) : ℕ) : ℝ) *
      (clebschGordan a b e p q k * clebschGordan e c D k r I) =
        clebschGordan a b e p q k * (Real.sqrt (((k + 1) * (e - k) : ℕ) : ℝ) *
            clebschGordan e c D (k + 1) r (I + 1)) +
          Real.sqrt (((r + 1) * (c - r) : ℕ) : ℝ) *
            (clebschGordan a b e p q k * clebschGordan e c D k (r + 1) (I + 1)) := fun k ↦ by
    rw [mul_left_comm, clebschGordan_lowering]
    ring
  simp only [hk, sum_add_distrib]
  rw [sum_mul_sqrt_mul_succ e (fun k ↦ clebschGordan a b e p q k)
    (fun k ↦ clebschGordan e c D k r (I + 1))]
  simp only [clebschGordan_lowering_truncated, add_mul, sum_add_distrib]
  rw [add_left_inj]
  congr 1 <;> exact sum_congr rfl fun k _ ↦ by ring

/-- Lowering the right coupled vector: `J₋ |j₁, (j₂ j₃) j₂₃; J M⟩` in coefficients. -/
theorem coupledRightCoeff_lowering (a b c f D I p q r : ℕ) :
    Real.sqrt (((p + 1) * (a - p) : ℕ) : ℝ) * coupledRightCoeff a b c f D (I + 1) (p + 1) q r +
        Real.sqrt (((q + 1) * (b - q) : ℕ) : ℝ) * coupledRightCoeff a b c f D (I + 1) p (q + 1) r +
        Real.sqrt (((r + 1) * (c - r) : ℕ) : ℝ) * coupledRightCoeff a b c f D (I + 1) p q (r + 1) =
      Real.sqrt (((I + 1) * (D - I) : ℕ) : ℝ) * coupledRightCoeff a b c f D I p q r := by
  simp only [coupledRightCoeff_eq_coupledLeftCoeff]
  linear_combination (-1 : ℝ) ^ ((b + c - f) / 2 + (a + f - D) / 2) *
    coupledLeftCoeff_lowering c b a f D I r q p

/-- **Independence of `M`**, one step: the recoupling coefficient at `M + 1` equals the one at
`M`. -/
private theorem recouplingCoefficient_succ {a b c e f D I : ℕ} (hI : I < D) :
    recouplingCoefficient a b c e f D (I + 1) = recouplingCoefficient a b c e f D I := by
  refine mul_left_cancel₀ (sqrt_succ_mul_sub_pos hI).ne' ?_
  rw [recouplingCoefficient_eq_sum, recouplingCoefficient_eq_sum,
    mul_sum_mul_eq_of_raising_of_lowering (coupledRightCoeff_raising a b c f D I)
      (coupledLeftCoeff_lowering a b c e D I)]
  simp only [mul_comm (coupledRightCoeff a b c f D I _ _ _)]

/-- **Independence of `M`**: the recoupling coefficient at any `M` equals the one at `M = J`. -/
theorem recouplingCoefficient_eq_of_le (a b c e f D : ℕ) {I : ℕ} (hI : I ≤ D) :
    recouplingCoefficient a b c e f D I = recouplingCoefficient a b c e f D D := by
  induction hI using Nat.decreasingInduction with
  | self => rfl
  | of_succ k hk ih => rw [← recouplingCoefficient_succ hk, ih]

/-! ### Orthogonality of the coupled vectors -/

/-- **Orthogonality of the coupled vectors** [Edmonds, §6.1]: the left coupled vector
`|(j₁ j₂) j₁₂, j₃; J M⟩` and the right coupled vector `|j₁, (j₂ j₃) j₂₃; J' M'⟩` are orthogonal
unless `J = J'` and `M = M'`, where their inner product is the recoupling coefficient. -/
theorem sum_coupledLeftCoeff_mul_coupledRightCoeff (a b c e f D D' I I' : ℕ) :
    ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1),
        coupledLeftCoeff a b c e D I p q r * coupledRightCoeff a b c f D' I' p q r =
      if D = D' ∧ I = I' then recouplingCoefficient a b c e f D I else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    exact (recouplingCoefficient_eq_sum a b c e f D I).symm
  by_cases hw : I ≤ D ∧ I' ≤ D' ∧ 2 * I + D' = 2 * I' + D
  swap
  · -- Out of range, or off a common weight `M = M'`, every term vanishes.
    refine sum_eq_zero fun p _ ↦ sum_eq_zero fun q _ ↦ sum_eq_zero fun r _ ↦ ?_
    by_cases hL : I ≤ D ∧ 2 * I + a + b + c = 2 * p + 2 * q + 2 * r + D
    · by_cases hR : I' ≤ D'
      · rw [coupledRightCoeff_eq_zero_of_ne (by omega), mul_zero]
      · rw [coupledRightCoeff_eq_zero_of_top_lt (not_le.1 hR), mul_zero]
    · rcases not_and_or.1 hL with hL | hL
      · rw [coupledLeftCoeff_eq_zero_of_top_lt (not_le.1 hL), zero_mul]
      · rw [coupledLeftCoeff_eq_zero_of_ne hL, zero_mul]
  obtain ⟨hI, hI', hw⟩ := hw
  -- At a common weight `M` of different spins, `J₊` and `J₋` act on the two vectors with
  -- different factors `(J - M)(J + M + 1)`, so their inner product vanishes.
  set W := ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1),
    coupledLeftCoeff a b c e D I p q r * coupledRightCoeff a b c f D' I' p q r
  have h₁ := mul_sum_mul_eq_of_raising_of_lowering (coupledRightCoeff_raising a b c f D' I')
    (coupledLeftCoeff_lowering a b c e D I)
  have h₂ := mul_sum_mul_eq_of_raising_of_lowering (coupledLeftCoeff_raising a b c e D I)
    (coupledRightCoeff_lowering a b c f D' I')
  simp only [mul_comm (coupledRightCoeff a b c f D' _ _ _ _)] at h₁ h₂
  have hx := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) ((I + 1) * (D - I)))
  have hy := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) ((I' + 1) * (D' - I')))
  have hW : ((((I + 1) * (D - I) : ℕ) : ℝ) - (((I' + 1) * (D' - I') : ℕ) : ℝ)) * W = 0 := by
    rw [← hx, ← hy]
    linear_combination Real.sqrt (((I' + 1) * (D' - I') : ℕ) : ℝ) * h₂ -
      Real.sqrt (((I + 1) * (D - I) : ℕ) : ℝ) * h₁
  exact (mul_eq_zero.1 hW).resolve_left (sub_ne_zero.2 fun hc ↦
    h (eq_and_eq_of_succ_mul_sub_eq hI hI' hw (Nat.cast_inj.1 hc)))

/-- **The recoupling theorem in the product basis** [Edmonds, §6.1]: the projection
of the right coupled vector `|j₁, (j₂ j₃) j₂₃; J M⟩` onto the coefficients
`(j₁ m₁ j₂ m₂ | j₁₂ m₁₂)` of the first two spins is the recoupling coefficient times
`(j₁₂ m₁₂ j₃ m₃ | J M)`. With an inadmissible triple, or an index out of range, both sides are
`0`. -/
theorem sum_clebschGordan_mul_coupledRightCoeff (a b c e f D I k r : ℕ) :
    ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1),
        clebschGordan a b e p q k * coupledRightCoeff a b c f D I p q r =
      recouplingCoefficient a b c e f D I * clebschGordan e c D k r I := by
  by_cases hkr : k ≤ e ∧ r ≤ c
  swap
  · rcases not_and_or.1 hkr with hk | hr
    · simp [clebschGordan_eq_zero_of_lt (not_le.1 hk),
        clebschGordan_eq_zero_of_lt_left (not_le.1 hk)]
    · simp [coupledRightCoeff_eq_zero_of_lt (Or.inr (Or.inr (not_le.1 hr))),
        clebschGordan_eq_zero_of_lt_right (not_le.1 hr)]
  -- Expand in the coupled basis of `j₁₂ ⊗ j₃` by completeness, summing over the pairs `(J', M')`;
  -- by orthogonality of the coupled vectors only `(J, M)` survives.
  have hcomp (k' r' : ℕ) : ∑ x ∈ (range (e + c + 1)).sigma fun D' ↦ range (D' + 1),
      clebschGordan e c x.1 k r x.2 * clebschGordan e c x.1 k' r' x.2 =
        if k = k' ∧ r = r' then 1 else 0 := by
    rw [← sum_clebschGordan_mul_clebschGordan_right hkr.1 hkr.2, sum_sigma']
  calc ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1),
        clebschGordan a b e p q k * coupledRightCoeff a b c f D I p q r
      = ∑ k' ∈ range (e + 1), ∑ r' ∈ range (c + 1), (if k = k' ∧ r = r' then 1 else 0) *
          ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1),
            clebschGordan a b e p q k' * coupledRightCoeff a b c f D I p q r' := by
        simp only [ite_and, ite_mul, one_mul, zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq,
          mem_range, Nat.lt_succ_iff, hkr.1, hkr.2, ite_true]
    _ = ∑ x ∈ (range (e + c + 1)).sigma fun D' ↦ range (D' + 1), clebschGordan e c x.1 k r x.2 *
          ∑ k' ∈ range (e + 1), ∑ r' ∈ range (c + 1), clebschGordan e c x.1 k' r' x.2 *
            ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1),
              clebschGordan a b e p q k' * coupledRightCoeff a b c f D I p q r' := by
        simp only [← hcomp, sum_mul]
        rw [sum_comm_cycle]
        refine sum_congr rfl fun x _ ↦ ?_
        simp only [mul_sum]
        exact sum_congr rfl fun k' _ ↦ sum_congr rfl fun r' _ ↦ sum_congr rfl fun p _ ↦
          sum_congr rfl fun q _ ↦ by ring
    _ = ∑ D' ∈ range (e + c + 1), ∑ I' ∈ range (D' + 1), clebschGordan e c D' k r I' *
          ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1), ∑ r' ∈ range (c + 1),
            coupledLeftCoeff a b c e D' I' p q r' * coupledRightCoeff a b c f D I p q r' := by
        rw [sum_sigma']
        refine sum_congr rfl fun x _ ↦ ?_
        congr 1
        simp only [coupledLeftCoeff_def, mul_sum, sum_mul]
        rw [sum_comm_pairs]
        refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
        rw [sum_comm]
        exact sum_congr rfl fun r' _ ↦ sum_congr rfl fun k' _ ↦ by ring
    _ = _ := by
        simp only [sum_coupledLeftCoeff_mul_coupledRightCoeff, mul_ite, mul_zero, ite_and,
          sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_range, Nat.lt_succ_iff]
        split_ifs with hD hI
        · ring
        · rw [clebschGordan_eq_zero_of_lt (not_le.1 hI), mul_zero]
        · rw [clebschGordan_eq_zero_of_not_isTriad fun h ↦ hD h.le_add, mul_zero]

/-- **The recoupling theorem in the product basis, left form** [Edmonds, §6.1]: the projection of
the left coupled vector `|(j₁ j₂) j₁₂, j₃; J M⟩` onto the coefficients `(j₂ m₂ j₃ m₃ | j₂₃ m₂₃)` of
its last two spins is the recoupling coefficient times `(j₁ m₁ j₂₃ m₂₃ | J M)`. With an
inadmissible triple, or an index out of range, both sides are `0`. -/
theorem sum_clebschGordan_mul_coupledLeftCoeff (a b c e f D I p l : ℕ) :
    ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1),
        clebschGordan b c f q r l * coupledLeftCoeff a b c e D I p q r =
      recouplingCoefficient a b c e f D I * clebschGordan a f D p l I := by
  -- Reversing the spins turns the left coupled vector into the right one of `(j₃, j₂, j₁)`.
  have hterm (q r : ℕ) : clebschGordan b c f q r l * coupledLeftCoeff a b c e D I p q r =
      (-1) ^ ((c + b - f) / 2) * (-1) ^ ((b + a - e) / 2 + (c + e - D) / 2) *
        (clebschGordan c b f r q l * coupledRightCoeff c b a e D I r q p) := by
    rw [coupledRightCoeff_eq_coupledLeftCoeff c b a e, clebschGordan_swap b c f,
      show b + c - f = c + b - f by omega]
    linear_combination -(-1 : ℝ) ^ ((c + b - f) / 2) * clebschGordan c b f r q l *
      coupledLeftCoeff a b c e D I p q r *
      neg_one_pow_mul_neg_one_pow (α := ℝ) ((b + a - e) / 2 + (c + e - D) / 2)
  calc _ = (-1) ^ ((c + b - f) / 2) * (-1) ^ ((b + a - e) / 2 + (c + e - D) / 2) *
        ∑ r ∈ range (c + 1), ∑ q ∈ range (b + 1),
          clebschGordan c b f r q l * coupledRightCoeff c b a e D I r q p := by
        simp only [hterm, ← mul_sum]
        rw [sum_comm]
    _ = _ := by
      rw [sum_clebschGordan_mul_coupledRightCoeff, ← recouplingCoefficient_reverse,
        clebschGordan_swap f a D]
      by_cases hT : IsTriad a b e ∧ IsTriad e c D ∧ IsTriad b c f ∧ IsTriad a f D
      swap
      · rw [recouplingCoefficient_eq_zero_of_not_isTriad hT]
        ring
      have l₁ := isTriad_iff_mod_two.1 hT.1
      have l₂ := isTriad_iff_mod_two.1 hT.2.1
      have l₃ := isTriad_iff_mod_two.1 hT.2.2.1
      have l₄ := isTriad_iff_mod_two.1 hT.2.2.2
      -- On the support the three signs multiply to `1`.
      have hs : (-1 : ℝ) ^ ((c + b - f) / 2) * (-1) ^ ((b + a - e) / 2 + (c + e - D) / 2) *
          (-1) ^ ((f + a - D) / 2) = 1 := by
        simp only [← pow_add]
        exact (Nat.even_iff.2 (by omega)).neg_one_pow
      linear_combination recouplingCoefficient a b c e f D I * clebschGordan a f D p l I * hs

/-! ### The recoupling matrix -/

/-- **Orthonormality of the right coupled vectors**: for admissible `(j₂, j₃, j₂₃)` and
`(j₁, j₂₃, J)` and `|M| ≤ J`, the inner product of the right coupled vectors
`|j₁, (j₂ j₃) j₂₃; J M⟩` and `|j₁, (j₂ j₃) j₂₃'; J' M'⟩` is `δ_{j₂₃ j₂₃'} δ_{J J'} δ_{M M'}`. -/
theorem sum_coupledRightCoeff_mul_coupledRightCoeff {a b c f f' D D' I I' : ℕ}
    (hf : IsTriad b c f) (hD : IsTriad a f D) (hI : I ≤ D) :
    ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1),
        coupledRightCoeff a b c f D I p q r * coupledRightCoeff a b c f' D' I' p q r =
      if f = f' ∧ D = D' ∧ I = I' then 1 else 0 := by
  -- Summing over `(m₂, m₃)` first, the orthogonality of the coefficients of `j₂ ⊗ j₃` leaves
  -- `δ_{j₂₃ j₂₃'}` times the orthogonality of the coefficients of `j₁ ⊗ j₂₃`.
  have h₂₃ (p : ℕ) : ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1),
      coupledRightCoeff a b c f D I p q r * coupledRightCoeff a b c f' D' I' p q r =
        ∑ l ∈ range (f + 1), ∑ l' ∈ range (f' + 1),
          clebschGordan a f D p l I * clebschGordan a f' D' p l' I' *
            ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1),
              clebschGordan b c f q r l * clebschGordan b c f' q r l' := by
    simp only [coupledRightCoeff_def, sum_mul, mul_sum]
    rw [sum_comm_pairs, sum_comm]
    exact sum_congr rfl fun l _ ↦ sum_congr rfl fun l' _ ↦ sum_congr rfl fun q _ ↦
      sum_congr rfl fun r _ ↦ by ring
  simp only [h₂₃]
  by_cases hff : f = f'
  · subst hff
    have h' (p : ℕ) : ∑ l ∈ range (f + 1), ∑ l' ∈ range (f + 1),
        clebschGordan a f D p l I * clebschGordan a f D' p l' I' *
          ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1),
            clebschGordan b c f q r l * clebschGordan b c f q r l' =
        ∑ l ∈ range (f + 1), clebschGordan a f D p l I * clebschGordan a f D' p l I' :=
      sum_congr rfl fun l hl ↦ by
        simp only [sum_clebschGordan_mul_clebschGordan hf (Nat.lt_succ_iff.1 (mem_range.1 hl)),
          true_and, mul_ite, mul_one, mul_zero, sum_ite_eq, hl, ite_true]
    simp only [h', sum_clebschGordan_mul_clebschGordan hD hI, true_and]
  · simp only [hff, false_and, ↓reduceIte]
    refine sum_eq_zero fun p _ ↦ sum_eq_zero fun l hl ↦ sum_eq_zero fun l' _ ↦ ?_
    simp only [sum_clebschGordan_mul_clebschGordan hf (Nat.lt_succ_iff.1 (mem_range.1 hl)), hff,
      false_and, ↓reduceIte, mul_zero]

/-- **Orthonormality of the left coupled vectors**: for admissible `(j₁, j₂, j₁₂)` and
`(j₁₂, j₃, J)` and `|M| ≤ J`, the inner product of the left coupled vectors
`|(j₁ j₂) j₁₂, j₃; J M⟩` and `|(j₁ j₂) j₁₂', j₃; J' M'⟩` is `δ_{j₁₂ j₁₂'} δ_{J J'} δ_{M M'}`. -/
theorem sum_coupledLeftCoeff_mul_coupledLeftCoeff {a b c e e' D D' I I' : ℕ}
    (he : IsTriad a b e) (hD : IsTriad e c D) (hI : I ≤ D) :
    ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1),
        coupledLeftCoeff a b c e D I p q r * coupledLeftCoeff a b c e' D' I' p q r =
      if e = e' ∧ D = D' ∧ I = I' then 1 else 0 := by
  -- Reversing the spins turns the left coupled vectors into right coupled vectors.
  simp only [coupledLeftCoeff_eq_coupledRightCoeff a b c,
    mul_mul_mul_comm _ (coupledRightCoeff _ _ _ _ _ _ _ _ _), ← mul_sum]
  rw [sum_comm_cycle, sum_congr rfl fun r _ ↦ sum_comm,
    sum_coupledRightCoeff_mul_coupledRightCoeff ((isTriad_comm _ _ _).1 he)
      ((isTriad_comm _ _ _).1 hD) hI]
  split_ifs with h
  · obtain ⟨rfl, rfl, rfl⟩ := h
    rw [mul_one, neg_one_pow_mul_neg_one_pow]
  · exact mul_zero _

/-- **The recoupling expansion** [Edmonds, §6.1]: the right coupled vector
`|j₁, (j₂ j₃) j₂₃; J M⟩` is the sum over `j₁₂` of the recoupling coefficients
`((j₁ j₂) j₁₂, j₃; J M | j₁, (j₂ j₃) j₂₃; J M)` times the left coupled vectors
`|(j₁ j₂) j₁₂, j₃; J M⟩`. -/
theorem sum_recouplingCoefficient_mul_coupledLeftCoeff (a b c f D I p q r : ℕ) :
    ∑ e ∈ range (a + b + 1),
        recouplingCoefficient a b c e f D I * coupledLeftCoeff a b c e D I p q r =
      coupledRightCoeff a b c f D I p q r := by
  by_cases hpq : p ≤ a ∧ q ≤ b
  swap
  · rcases not_and_or.1 hpq with hp | hq
    · simp [coupledLeftCoeff_eq_zero_of_lt (Or.inl (not_le.1 hp)),
        coupledRightCoeff_eq_zero_of_lt (Or.inl (not_le.1 hp))]
    · simp [coupledLeftCoeff_eq_zero_of_lt (Or.inr (Or.inl (not_le.1 hq))),
        coupledRightCoeff_eq_zero_of_lt (Or.inr (Or.inl (not_le.1 hq)))]
  -- Each term is the projection of the right coupled vector onto `(j₁ m₁ j₂ m₂ | j₁₂ m₁₂)`, and
  -- the completeness of these coefficients reassembles the right coupled vector.
  calc ∑ e ∈ range (a + b + 1),
        recouplingCoefficient a b c e f D I * coupledLeftCoeff a b c e D I p q r
      = ∑ e ∈ range (a + b + 1), ∑ k ∈ range (e + 1),
          clebschGordan a b e p q k * ∑ p' ∈ range (a + 1), ∑ q' ∈ range (b + 1),
            clebschGordan a b e p' q' k * coupledRightCoeff a b c f D I p' q' r := by
        refine sum_congr rfl fun e _ ↦ ?_
        rw [coupledLeftCoeff_def, mul_sum]
        exact sum_congr rfl fun k _ ↦ by
          rw [sum_clebschGordan_mul_coupledRightCoeff]
          ring
    _ = ∑ p' ∈ range (a + 1), ∑ q' ∈ range (b + 1), coupledRightCoeff a b c f D I p' q' r *
          ∑ e ∈ range (a + b + 1), ∑ k ∈ range (e + 1),
            clebschGordan a b e p q k * clebschGordan a b e p' q' k := by
        simp only [mul_sum]
        refine (sum_congr rfl fun e _ ↦ sum_comm_cycle.symm).trans ?_
        rw [← sum_comm_cycle]
        exact sum_congr rfl fun p' _ ↦ sum_congr rfl fun q' _ ↦ sum_congr rfl fun e _ ↦
          sum_congr rfl fun k _ ↦ by ring
    _ = coupledRightCoeff a b c f D I p q r := by
        simp only [sum_clebschGordan_mul_clebschGordan_right hpq.1 hpq.2,
          ite_and, mul_ite, mul_one, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq,
          mem_range, Nat.lt_succ_iff, hpq.1, hpq.2, ite_true]

/-- **The inverse recoupling expansion** [Edmonds, §6.1]: the left coupled vector
`|(j₁ j₂) j₁₂, j₃; J M⟩` is the sum over `j₂₃` of the recoupling coefficients
`((j₁ j₂) j₁₂, j₃; J M | j₁, (j₂ j₃) j₂₃; J M)` times the right coupled vectors
`|j₁, (j₂ j₃) j₂₃; J M⟩`. -/
theorem sum_recouplingCoefficient_mul_coupledRightCoeff (a b c e D I p q r : ℕ) :
    ∑ f ∈ range (b + c + 1),
        recouplingCoefficient a b c e f D I * coupledRightCoeff a b c f D I p q r =
      coupledLeftCoeff a b c e D I p q r := by
  -- This is the recoupling expansion for the reversed spins `(j₃, j₂, j₁)`; the signs of the
  -- reversal agree wherever the recoupling coefficient is nonzero.
  have hterm (f : ℕ) : recouplingCoefficient a b c e f D I * coupledRightCoeff a b c f D I p q r =
      (-1) ^ ((b + a - e) / 2 + (c + e - D) / 2) *
        (recouplingCoefficient c b a f e D I * coupledLeftCoeff c b a f D I r q p) := by
    rw [recouplingCoefficient_reverse, coupledRightCoeff_eq_coupledLeftCoeff]
    by_cases h : IsTriad a b e ∧ IsTriad e c D ∧ IsTriad b c f ∧ IsTriad a f D
    · have l₁ := isTriad_iff_mod_two.1 h.1
      have l₂ := isTriad_iff_mod_two.1 h.2.1
      have l₃ := isTriad_iff_mod_two.1 h.2.2.1
      have l₄ := isTriad_iff_mod_two.1 h.2.2.2
      rw [neg_one_pow_congr (n := (b + c - f) / 2 + (a + f - D) / 2)
        (m := (b + a - e) / 2 + (c + e - D) / 2) (by simp only [Nat.even_iff]; omega)]
      ring
    · rw [← recouplingCoefficient_reverse, recouplingCoefficient_eq_zero_of_not_isTriad h]
      ring
  rw [sum_congr rfl fun f _ ↦ hterm f, ← mul_sum, add_comm b c,
    sum_recouplingCoefficient_mul_coupledLeftCoeff, coupledLeftCoeff_eq_coupledRightCoeff]

/-- **Orthogonality of the recoupling matrix** [Edmonds, §6.1]: for admissible `(j₂, j₃, j₂₃)` and
`(j₁, j₂₃, J)` and `|M| ≤ J`,
`Σ_{j₁₂} ((j₁ j₂) j₁₂, j₃; J M | j₁, (j₂ j₃) j₂₃; J M)
((j₁ j₂) j₁₂, j₃; J M | j₁, (j₂ j₃) j₂₃'; J M) = δ_{j₂₃ j₂₃'}`. -/
theorem sum_recouplingCoefficient_mul_recouplingCoefficient {a b c f f' D I : ℕ}
    (hf : IsTriad b c f) (hD : IsTriad a f D) (hI : I ≤ D) :
    ∑ e ∈ range (a + b + 1),
        recouplingCoefficient a b c e f D I * recouplingCoefficient a b c e f' D I =
      if f = f' then 1 else 0 := by
  -- Write the recoupling coefficient of `j₂₃'` as the inner product of the left coupled vector
  -- with the right coupled vector of `j₂₃'`, and resum over `j₁₂` by the recoupling expansion.
  calc ∑ e ∈ range (a + b + 1),
        recouplingCoefficient a b c e f D I * recouplingCoefficient a b c e f' D I
      = ∑ e ∈ range (a + b + 1), recouplingCoefficient a b c e f D I *
          ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1),
            coupledLeftCoeff a b c e D I p q r * coupledRightCoeff a b c f' D I p q r := by
        refine sum_congr rfl fun e _ ↦ ?_
        rw [sum_coupledLeftCoeff_mul_coupledRightCoeff, ite_eq_left ⟨rfl, rfl⟩]
    _ = ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1),
          (∑ e ∈ range (a + b + 1),
            recouplingCoefficient a b c e f D I * coupledLeftCoeff a b c e D I p q r) *
          coupledRightCoeff a b c f' D I p q r := by
        simp only [mul_sum, sum_mul]
        refine sum_comm.trans (sum_congr rfl fun p _ ↦ sum_comm.trans (sum_congr rfl fun q _ ↦
          sum_comm.trans (sum_congr rfl fun r _ ↦ sum_congr rfl fun e _ ↦ ?_)))
        ring
    _ = if f = f' then 1 else 0 := by
        simp only [sum_recouplingCoefficient_mul_coupledLeftCoeff,
          sum_coupledRightCoeff_mul_coupledRightCoeff hf hD hI, and_self, and_true]

/-- **Orthogonality of the recoupling matrix, rows** [Edmonds, §6.1]: for admissible
`(j₁, j₂, j₁₂)` and `(j₁₂, j₃, J)` and `|M| ≤ J`,
`Σ_{j₂₃} ((j₁ j₂) j₁₂, j₃; J M | j₁, (j₂ j₃) j₂₃; J M)
((j₁ j₂) j₁₂', j₃; J M | j₁, (j₂ j₃) j₂₃; J M) = δ_{j₁₂ j₁₂'}`. -/
theorem sum_recouplingCoefficient_mul_recouplingCoefficient_right {a b c e e' D I : ℕ}
    (he : IsTriad a b e) (hD : IsTriad e c D) (hI : I ≤ D) :
    ∑ f ∈ range (b + c + 1),
        recouplingCoefficient a b c e f D I * recouplingCoefficient a b c e' f D I =
      if e = e' then 1 else 0 := by
  -- This is the orthogonality of the columns for the reversed spins `(j₃, j₂, j₁)`.
  simp only [recouplingCoefficient_reverse a b c]
  rw [add_comm b c, sum_recouplingCoefficient_mul_recouplingCoefficient ((isTriad_comm _ _ _).1 he)
    ((isTriad_comm _ _ _).1 hD) hI]

/-! ### The row symmetry -/

/-- The sum over `M` of the recoupling coefficients is `2J + 1` times the one at `M = J`. -/
private theorem sum_recouplingCoefficient (a b c e f D : ℕ) :
    ∑ I ∈ range (D + 1), recouplingCoefficient a b c e f D I =
      ((D : ℝ) + 1) * recouplingCoefficient a b c e f D D := by
  rw [sum_congr rfl fun I hI ↦ recouplingCoefficient_eq_of_le a b c e f D
    (Nat.lt_succ_iff.1 (mem_range.1 hI)), sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

/-- One term of the sum over all magnetic numbers in `recouplingCoefficient_swap_rows`: each
coefficient is a rotated and swapped coefficient of the other side. -/
private theorem clebschGordan_mul_swap_rows {a b c e f D : ℕ} (h₁ : IsTriad a b e)
    (h₂ : IsTriad e c D) (h₃ : IsTriad b c f) (h₄ : IsTriad a f D) :
    ∀ I ∈ range (D + 1), ∀ i₁ ∈ range (a + 1), ∀ i₂ ∈ range (b + 1),
      ∀ i₃ ∈ range (c + 1), ∀ i₁₂ ∈ range (e + 1), ∀ i₂₃ ∈ range (f + 1),
      clebschGordan a b e i₁ i₂ i₁₂ * clebschGordan e c D i₁₂ i₃ I *
          clebschGordan b c f i₂ i₃ i₂₃ * clebschGordan a f D i₁ i₂₃ I =
        ((D : ℝ) + 1) / ((b : ℝ) + 1) *
          (clebschGordan c D e i₃ (D - I) (e - i₁₂) * clebschGordan e a b (e - i₁₂) i₁ (b - i₂) *
            clebschGordan D a f (D - I) i₁ (f - i₂₃) *
            clebschGordan c f b i₃ (f - i₂₃) (b - i₂)) := by
  have l₁ := isTriad_iff_mod_two.1 h₁
  have l₂ := isTriad_iff_mod_two.1 h₂
  have l₃ := isTriad_iff_mod_two.1 h₃
  have l₄ := isTriad_iff_mod_two.1 h₄
  have hsign : ∀ i₁ i₃ : ℕ, (-1 : ℝ) ^ (a - i₁) * (-1) ^ ((a + e - b) / 2) *
      ((-1) ^ ((e + c - D) / 2) * (-1) ^ (c - i₃)) * ((-1) ^ ((b + c - f) / 2) * (-1) ^ (c - i₃)) *
      ((-1) ^ (a - i₁) * (-1) ^ ((a + D - f) / 2)) = 1 := fun i₁ i₃ ↦ by
    simp only [← pow_add]
    exact (Nat.even_iff.2 (by omega)).neg_one_pow
  have hsqrt : Real.sqrt (((e : ℝ) + 1) / ((b : ℝ) + 1)) *
      Real.sqrt (((D : ℝ) + 1) / ((e : ℝ) + 1)) * Real.sqrt (((f : ℝ) + 1) / ((b : ℝ) + 1)) *
      Real.sqrt (((D : ℝ) + 1) / ((f : ℝ) + 1)) = ((D : ℝ) + 1) / ((b : ℝ) + 1) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (D + 1) / (b + 1))]
    congr 1
    field_simp
  intro I hI i₁ _ i₂ hi₂ i₃ _ i₁₂ hi₁₂ i₂₃ hi₂₃
  simp only [mem_range, Nat.lt_succ_iff] at hI hi₂ hi₁₂ hi₂₃
  rw [clebschGordan_rotate hi₂ hi₁₂, clebschGordan_swap a e b,
    clebschGordan_swap e c D, clebschGordan_rotate hi₁₂ hI,
    clebschGordan_swap b c f, clebschGordan_rotate hi₂ hi₂₃,
    clebschGordan_rotate hi₂₃ hI, clebschGordan_swap a D f]
  rw [← hsqrt]
  linear_combination (clebschGordan c D e i₃ (D - I) (e - i₁₂) *
    clebschGordan e a b (e - i₁₂) i₁ (b - i₂) * clebschGordan D a f (D - I) i₁ (f - i₂₃) *
    clebschGordan c f b i₃ (f - i₂₃) (b - i₂) *
    (Real.sqrt (((e : ℝ) + 1) / ((b : ℝ) + 1)) * Real.sqrt (((D : ℝ) + 1) / ((e : ℝ) + 1)) *
      Real.sqrt (((f : ℝ) + 1) / ((b : ℝ) + 1)) *
      Real.sqrt (((D : ℝ) + 1) / ((f : ℝ) + 1)))) * hsign i₁ i₃

/-- The row symmetry for admissible triples. -/
private theorem recouplingCoefficient_swap_rows_of_isTriad {a b c e f D : ℕ} (h₁ : IsTriad a b e)
    (h₂ : IsTriad e c D) (h₃ : IsTriad b c f) (h₄ : IsTriad a f D) :
    recouplingCoefficient a b c e f D D = recouplingCoefficient c D a e f b b := by
  have key := clebschGordan_mul_swap_rows h₁ h₂ h₃ h₄
  have hsum : ∑ I ∈ range (D + 1), recouplingCoefficient a b c e f D I =
      ((D : ℝ) + 1) / ((b : ℝ) + 1) *
        ∑ I ∈ range (b + 1), recouplingCoefficient c D a e f b I := by
    simp only [recouplingCoefficient_def]
    rw [sum_comm_pairs, mul_sum]
    conv_rhs => rw [← sum_flip (n := b) _]
    refine sum_congr rfl fun i₂ hi₂ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun i₃ hi₃ ↦ ?_
    rw [mul_sum, ← sum_flip (n := D) _]
    refine sum_congr rfl fun I hI ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun i₁ hi₁ ↦ ?_
    rw [mul_sum, ← sum_flip (n := e) _]
    refine sum_congr rfl fun i₁₂ hi₁₂ ↦ ?_
    rw [mul_sum, ← sum_flip (n := f) _]
    refine sum_congr rfl fun i₂₃ hi₂₃ ↦ ?_
    simp only [mem_range, Nat.lt_succ_iff] at hI hi₂ hi₁₂ hi₂₃
    rw [key (D - I) (mem_range.2 (by omega)) i₁ hi₁ i₂ (mem_range.2 (by omega)) i₃ hi₃
      (e - i₁₂) (mem_range.2 (by omega)) (f - i₂₃) (mem_range.2 (by omega)),
      Nat.sub_sub_self hI, Nat.sub_sub_self hi₁₂, Nat.sub_sub_self hi₂₃]
  rw [sum_recouplingCoefficient, sum_recouplingCoefficient] at hsum
  have hb : (b : ℝ) + 1 ≠ 0 := by positivity
  have hD : (D : ℝ) + 1 ≠ 0 := by positivity
  have h' : ((D : ℝ) + 1) / ((b : ℝ) + 1) * (((b : ℝ) + 1) * recouplingCoefficient c D a e f b b) =
      ((D : ℝ) + 1) * recouplingCoefficient c D a e f b b := by
    field_simp
  exact mul_left_cancel₀ hD (hsum.trans h')

/-- **The row symmetry of the recoupling coefficient**:
`((j₁ j₂) j₁₂, j₃; J M | j₁, (j₂ j₃) j₂₃; J M) = ((j₃ J) j₁₂, j₁; j₂ M' | j₃, (J j₁) j₂₃; j₂ M')`
for all magnetic numbers `M` and `M'`, the counterpart of `TauCeti.SU2.sixJ_swap_rows`. With an
inadmissible triple both sides are `0`. -/
theorem recouplingCoefficient_swap_rows (a b c e f D : ℕ) {I I' : ℕ} (hI : I ≤ D)
    (hI' : I' ≤ b) :
    recouplingCoefficient a b c e f D I = recouplingCoefficient c D a e f b I' := by
  rw [recouplingCoefficient_eq_of_le _ _ _ _ _ _ hI, recouplingCoefficient_eq_of_le _ _ _ _ _ _ hI']
  by_cases h : IsTriad a b e ∧ IsTriad e c D ∧ IsTriad b c f ∧ IsTriad a f D
  · exact recouplingCoefficient_swap_rows_of_isTriad h.1 h.2.1 h.2.2.1 h.2.2.2
  · rw [recouplingCoefficient_eq_zero_of_not_isTriad h,
      recouplingCoefficient_eq_zero_of_not_isTriad fun h' ↦ h ⟨(isTriad_rotate _ _ _).1 h'.2.1,
        (isTriad_rotate _ _ _).2 h'.1, (isTriad_rotate _ _ _).2 h'.2.2.2,
        (isTriad_rotate _ _ _).1 h'.2.2.1⟩]

end TauCeti.SU2
