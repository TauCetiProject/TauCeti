/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.ClebschGordan.Recoupling.SixJ
public import TauCeti.RepresentationTheory.SU2.ClebschGordan.ThreeJ.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The 6-j symbol through 3-j symbols

Two corollaries of the recoupling theorem `TauCeti.SU2.recouplingCoefficient_eq_sixJ`, with
`m_r = i_r - j_r` and `m'_r = k_r - l_r` for the doubled spins
`(a, b, c, d, e, f) = 2(j₁, j₂, j₃, l₁, l₂, l₃)`:

* `TauCeti.SU2.sixJ_eq_sum_threeJ`: the 6-j symbol is a sum of products of four 3-j symbols
  (DLMF 34.4.1),
  `{j₁ j₂ j₃; l₁ l₂ l₃} = Σ_{m m'} (-1)^{Σ (l_r + m'_r)} (j₁ j₂ j₃; m₁ m₂ m₃)
  (j₁ l₂ l₃; m₁ m'₂ -m'₃) (l₁ j₂ l₃; -m'₁ m₂ m'₃) (l₁ l₂ j₃; m'₁ -m'₂ m₃)`;
* `TauCeti.SU2.threeJ_mul_sixJ`: a 3-j symbol times a 6-j symbol is a sum of products of three
  3-j symbols [Edmonds, (6.2.8)], (DLMF 34.5.23),
  `(j₁ j₂ j₃; m₁ m₂ m₃) {j₁ j₂ j₃; l₁ l₂ l₃} = Σ_{m'} (-1)^{Σ (l_r + m'_r)}
  (j₁ l₂ l₃; m₁ m'₂ -m'₃) (l₁ j₂ l₃; -m'₁ m₂ m'₃) (l₁ l₂ j₃; m'₁ -m'₂ m₃)`.

In indices the sign `(-1)^{Σ (l_r + m'_r)}` is `(-1)^{k₁ + k₂ + k₃}`. Both identities hold for all
arguments: with an inadmissible triple, or an index out of range, both sides are `0`.

## Proof

For `TauCeti.SU2.threeJ_mul_sixJ`, the recoupling theorem in the product basis,
`TauCeti.SU2.sum_clebschGordan_mul_coupledRightCoeff`, projects the right coupled vector onto the
coupled spin of its first two factors. It is a sum of products of three Clebsch–Gordan
coefficients equal to the recoupling coefficient times one Clebsch–Gordan coefficient, and the
recoupling coefficient is a multiple of the 6-j symbol by the recoupling theorem. For the three
spins `(l₂, l₃, j₂)`, coupled to `j₁` (first two), `l₁` (last two) and `j₃` (all three), each
Clebsch–Gordan coefficient is a 3-j symbol (`TauCeti.SU2.clebschGordan_eq_threeJ`, DLMF 34.1.1),
and the symmetries of the 3-j symbol bring the three symbols to the form of DLMF 34.5.23; on the
support the signs agree.

`TauCeti.SU2.sixJ_eq_sum_threeJ` follows: multiplied by `(j₁ j₂ j₃; m₁ m₂ m₃)`, the summand of
DLMF 34.5.23 is the summand of DLMF 34.4.1, and `Σ_{m₁ m₂ m₃} (j₁ j₂ j₃; m₁ m₂ m₃)² = 1` for an
admissible triple by the orthogonality of the 3-j symbols (`TauCeti.SU2.sum_threeJ_mul_threeJ`).

## Prior formalizations

The statements, with these names, follow the prior formalization lean-SFVK of B. J. Braams
(<https://github.com/bjbraams/lean-SFVK>, Apache-2.0), commit `2a512fe`, file
`SFVK/ClebschGordan/SixJ.lean`, where they are stated without proof.

lean-DLMF of B. J. Braams (<https://github.com/bjbraams/lean-DLMF>, Apache-2.0), commit `6f46232`,
proves both identities for rational spins: DLMF 34.4.1 as `wigner6j_eq_sum_threeJ`
(`DLMF/WignerSymbols/SixJDefinition.lean`) and DLMF 34.5.23 as `wigner3j_mul_wigner6j`
(`DLMF/WignerSymbols/SixJ.lean`). There the contraction of three 3-j symbols is invariant under
raising and lowering, hence a multiple of the 3-j symbol; 34.4.1 follows by evaluating the
contraction at one point with transformations of hypergeometric sums, and 34.5.23 from 34.4.1. This
file follows a different route, in the other direction: 34.5.23 comes from the recoupling theorem
through the projection of the right coupled vector, and 34.4.1 from 34.5.23.

Another file of lean-DLMF at that commit, `DLMF/WignerSymbols/Recoupling.lean`, connects the
recoupling coefficient and 34.5.23 in the opposite direction (`sum_four_clebschGordan_eq_wigner6j`,
the recoupling theorem from 34.5.23). There a product of Clebsch–Gordan coefficients is written as
the summand of 34.5.23 by the symmetries of the 3-j symbol and a phase lemma
(`clebschGordan_product_eq_threeJ_product`, `phase_threeSpin`), and an outer 3-j symbol is removed
by the orthogonality of the 3-j symbols (`sum_wigner3j_sq_of_projection`). The term-by-term
conversion here, `clebschGordan_mul_mul_eq_threeJ` with its sign lemma, and the contraction of
34.5.23 against a 3-j symbol in `TauCeti.SU2.sixJ_eq_sum_threeJ` follow the same pattern.

## References

* [Edmonds] A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press,
  1957, §6.1–6.2, (6.2.8), p. 95.
* NIST Digital Library of Mathematical Functions, (34.4.1) and (34.5.23),
  <https://dlmf.nist.gov/34.4>, <https://dlmf.nist.gov/34.5>.
-/

public section

namespace TauCeti.SU2

open Finset

/-! ### A 3-j symbol times a 6-j symbol -/

/-- The signs of `clebschGordan_mul_mul_eq_threeJ` agree on the support of the three 3-j
symbols, which gives their admissible triples and the selection rule `w₁` of the first one. -/
private theorem neg_one_pow_mul_mul {a b c d e f i₁ i₃ p q l : ℕ} (hi₃ : i₃ ≤ c) (hq : q ≤ f)
    (h₁ : IsTriad a e f) (h₂ : IsTriad d b f) (h₃ : IsTriad d e c)
    (w₁ : 2 * (i₁ + (e - p) + (f - q)) = a + e + f) :
    (-1 : ℝ) ^ ((e + f - a) / 2 + i₁ + f) * (-1) ^ ((a + e + f) / 2) *
        (-1) ^ ((f + b - d) / 2 + l + b) * (-1) ^ ((b + d + f) / 2) *
        (-1) ^ ((e + d - c) / 2 + (c - i₃) + d) * (-1) ^ ((e + d + c) / 2) =
      (-1) ^ (c + i₃ + (a + e + f) / 2) * (-1) ^ (l + (e - p) + q) := by
  have l₁ := isTriad_iff_mod_two.1 h₁
  have l₂ := isTriad_iff_mod_two.1 h₂
  have l₃ := isTriad_iff_mod_two.1 h₃
  simp only [← pow_add]
  refine neg_one_pow_congr ?_
  simp only [Nat.even_iff]
  -- The half-sums, and `e - p`, are named before `omega`, which otherwise splits on every
  -- truncated subtraction.
  have e₁ : (e + f - a) / 2 + (a + e + f) / 2 = e + f := by omega
  have e₂ : (f + b - d) / 2 + (b + d + f) / 2 = f + b := by omega
  have e₃ : (e + d - c) / 2 + (e + d + c) / 2 = e + d := by omega
  have e₄ : 2 * ((a + e + f) / 2) = a + e + f := by omega
  generalize (e + f - a) / 2 = A₁ at *
  generalize (a + e + f) / 2 = A₂ at *
  generalize (f + b - d) / 2 = A₃ at *
  generalize (b + d + f) / 2 = A₄ at *
  generalize (e + d - c) / 2 = A₅ at *
  generalize (e + d + c) / 2 = A₆ at *
  generalize e - p = P at *
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hi₃
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le hq
  simp only [Nat.add_sub_cancel_left] at *
  omega

/-- One term of the recoupling theorem in the product basis in 3-j symbols: the product of the
three Clebsch–Gordan coefficients is `(-1)^{j₃ - m₃ + j₁ + l₂ + l₃} √((2j₁ + 1)(2l₁ + 1)(2j₃ + 1))`
times the summand of DLMF 34.5.23 at `m'₁ = m_l`, `m'₂ = -m_p`, `m'₃ = m_q`. The index `e - (e - p)`
is left unsimplified so that the summand is a function of `k₂ = e - p`, as the reflection of the sum
over `m_p` needs. -/
private theorem clebschGordan_mul_mul_eq_threeJ {a b c d e f i₁ i₂ i₃ p q l : ℕ} (hi₃ : i₃ ≤ c)
    (hp : p ≤ e) :
    clebschGordan e f a p q i₁ * (clebschGordan f b d q i₂ l * clebschGordan e d c p l (c - i₃)) =
      (-1) ^ (c + i₃ + (a + e + f) / 2) *
        (Real.sqrt (a + 1) * Real.sqrt (d + 1) * Real.sqrt (c + 1)) *
        ((-1) ^ (l + (e - p) + q) * threeJ a e f i₁ (e - p) (f - q) * threeJ d b f (d - l) i₂ q *
          threeJ d e c l (e - (e - p)) i₃) := by
  by_cases hr : i₁ ≤ a ∧ q ≤ f ∧ l ≤ d
  swap
  · -- Out of range of `m₁`, `m_q` or `m_l`, both sides vanish.
    rcases not_and_or.1 hr with h | h
    · simp [clebschGordan_eq_zero_of_lt (not_le.1 h),
        threeJ_eq_zero_of_notMem_support (d₁ := a) fun h' ↦ h h'.2.1]
    rcases not_and_or.1 h with h | h
    · simp [clebschGordan_eq_zero_of_lt_right (not_le.1 h),
        threeJ_eq_zero_of_notMem_support (d₃ := f) (i₃ := q) fun h' ↦ h h'.2.2.2.1]
    · simp [clebschGordan_eq_zero_of_lt (d₁ := f) (d₂ := b) (not_le.1 h) q i₂,
        threeJ_eq_zero_of_notMem_support (d₁ := d) (i₁ := l) fun h' ↦ h h'.2.1]
  obtain ⟨hi₁, hq, hl⟩ := hr
  -- Each coefficient is a 3-j symbol (DLMF 34.1.1). Then `(l₂ l₃ j₁)` is cycled and reflected
  -- to `(j₁ l₂ l₃; m₁ -m_p -m_q)`, and `(l₃ j₂ l₁)` and `(l₂ l₁ j₃)` have two columns exchanged.
  rw [clebschGordan_eq_threeJ e f a p q hi₁, clebschGordan_eq_threeJ f b d q i₂ hl,
    clebschGordan_eq_threeJ e d c p l (Nat.sub_le c i₃), Nat.sub_sub_self hi₃,
    ← threeJ_cycle a e f (a - i₁) p q, threeJ_reflect (Nat.sub_le a i₁) hp hq,
    Nat.sub_sub_self hi₁, threeJ_cycle f b d q i₂ (d - l), threeJ_swap b d f i₂ (d - l) q,
    threeJ_swap e d c p l i₃, Nat.sub_sub_self hp]
  by_cases hX : threeJ a e f i₁ (e - p) (f - q) ≠ 0 ∧ threeJ d b f (d - l) i₂ q ≠ 0 ∧
      threeJ d e c l p i₃ ≠ 0
  swap
  · -- Off the support one of the three symbols is `0`, and so are both sides.
    simp only [not_and_or, not_not] at hX
    rcases hX with h | h | h <;> simp [h]
  obtain ⟨h₁, h₂, h₃⟩ := hX
  obtain ⟨t₁, -, -, -, w₁⟩ := mem_support_of_threeJ_ne_zero h₁
  linear_combination Real.sqrt (a + 1) * Real.sqrt (d + 1) * Real.sqrt (c + 1) *
    threeJ a e f i₁ (e - p) (f - q) * threeJ d b f (d - l) i₂ q * threeJ d e c l p i₃ *
    neg_one_pow_mul_mul (l := l) (p := p) hi₃ hq t₁ (mem_support_of_threeJ_ne_zero h₂).1
      (mem_support_of_threeJ_ne_zero h₃).1 w₁

/-- The projection of the right coupled vector in
`TauCeti.SU2.sum_clebschGordan_mul_coupledRightCoeff`, for the three spins `(l₂, l₃, j₂)`, coupled
to `j₁` (first two), `l₁` (last two) and `j₃` (all three), is
`(-1)^{j₃ - m₃ + j₁ + l₂ + l₃} √((2j₁ + 1)(2l₁ + 1)(2j₃ + 1))` times the sum of DLMF 34.5.23. -/
private theorem sum_clebschGordan_mul_coupledRightCoeff_eq_sum_threeJ {a b c d e f i₁ i₂ i₃ : ℕ}
    (hi₃ : i₃ ≤ c) :
    ∑ p ∈ range (e + 1), ∑ q ∈ range (f + 1),
        clebschGordan e f a p q i₁ * coupledRightCoeff e f b d c (c - i₃) p q i₂ =
      (-1) ^ (c + i₃ + (a + e + f) / 2) *
        (Real.sqrt (a + 1) * Real.sqrt (d + 1) * Real.sqrt (c + 1)) *
        ∑ k₁ ∈ range (d + 1), ∑ k₂ ∈ range (e + 1), ∑ k₃ ∈ range (f + 1),
          (-1) ^ (k₁ + k₂ + k₃) * threeJ a e f i₁ k₂ (f - k₃) * threeJ d b f (d - k₁) i₂ k₃ *
            threeJ d e c k₁ (e - k₂) i₃ := by
  calc _ = ∑ p ∈ range (e + 1), ∑ q ∈ range (f + 1), ∑ l ∈ range (d + 1),
        (-1) ^ (c + i₃ + (a + e + f) / 2) *
          (Real.sqrt (a + 1) * Real.sqrt (d + 1) * Real.sqrt (c + 1)) *
          ((-1) ^ (l + (e - p) + q) * threeJ a e f i₁ (e - p) (f - q) *
            threeJ d b f (d - l) i₂ q * threeJ d e c l (e - (e - p)) i₃) := by
        simp only [coupledRightCoeff_def, mul_sum]
        refine sum_congr rfl fun p hp ↦ sum_congr rfl fun q _ ↦ sum_congr rfl fun l _ ↦ ?_
        exact clebschGordan_mul_mul_eq_threeJ hi₃ (Nat.lt_succ_iff.1 (mem_range.1 hp))
    _ = _ := by
        -- Bring `m_l` outside and reflect `m_p`. The summand is kept in the form `F (e - p)`, with
        -- the index `e - (e - p)` unsimplified, so that it is `Finset.sum_flip`'s left side up to
        -- beta reduction, which the final `rfl` checks.
        simp only [mul_sum]
        rw [sum_comm_cycle]
        refine sum_congr rfl fun l _ ↦ Eq.trans ?_ (sum_flip _)
        rfl

/-- **A 3-j symbol times a 6-j symbol** [Edmonds, (6.2.8)], (DLMF 34.5.23), with
`m_r = i_r - j_r`, `m'_r = k_r - l_r` and the sign `(-1)^{Σ (l_r + m'_r)} = (-1)^{k₁ + k₂ + k₃}`:
`(j₁ j₂ j₃; m₁ m₂ m₃) {j₁ j₂ j₃; l₁ l₂ l₃} = Σ_{m'} (-1)^{Σ (l_r + m'_r)}
(j₁ l₂ l₃; m₁ m'₂ -m'₃) (l₁ j₂ l₃; -m'₁ m₂ m'₃) (l₁ l₂ j₃; m'₁ -m'₂ m₃)`. With an inadmissible
triple, or an index out of range, both sides are `0`. -/
theorem threeJ_mul_sixJ (a b c d e f i₁ i₂ i₃ : ℕ) :
    threeJ a b c i₁ i₂ i₃ * sixJ a b c d e f =
      ∑ k₁ ∈ range (d + 1), ∑ k₂ ∈ range (e + 1), ∑ k₃ ∈ range (f + 1),
        (-1) ^ (k₁ + k₂ + k₃) * threeJ a e f i₁ k₂ (f - k₃) * threeJ d b f (d - k₁) i₂ k₃ *
          threeJ d e c k₁ (e - k₂) i₃ := by
  by_cases hi₃ : i₃ ≤ c
  swap
  · -- For `m₃` out of range both sides vanish.
    rw [threeJ_eq_zero_of_notMem_support fun h ↦ hi₃ h.2.2.2.1, zero_mul]
    exact (sum_eq_zero fun k₁ _ ↦ sum_eq_zero fun k₂ _ ↦ sum_eq_zero fun k₃ _ ↦ by
      rw [threeJ_eq_zero_of_notMem_support (d₃ := c) fun h' ↦ hi₃ h'.2.2.2.1, mul_zero]).symm
  -- The recoupling theorem in the product basis for the spins `(l₂, l₃, j₂)`.
  have key := sum_clebschGordan_mul_coupledRightCoeff e f b a d c (c - i₃) i₁ i₂
  rw [sum_clebschGordan_mul_coupledRightCoeff_eq_sum_threeJ hi₃,
    recouplingCoefficient_eq_sixJ e f b a d c (Nat.sub_le c i₃),
    clebschGordan_eq_threeJ a b c i₁ i₂ (Nat.sub_le c i₃), Nat.sub_sub_self hi₃,
    ← sixJ_swap_rows b c a e f d, ← sixJ_cycle_columns a b c d e f,
    Real.sqrt_mul (by positivity)] at key
  have hσ : (-1 : ℝ) ^ (c + i₃ + (a + e + f) / 2) *
      (Real.sqrt (a + 1) * Real.sqrt (d + 1) * Real.sqrt (c + 1)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  refine (mul_left_cancel₀ hσ (key.trans ?_)).symm
  by_cases h0 : threeJ a b c i₁ i₂ i₃ ≠ 0 ∧ sixJ a b c d e f ≠ 0
  swap
  · -- Off the support both sides are `0`.
    simp only [not_and_or, not_not] at h0
    rcases h0 with h | h <;> simp [h]
  -- On the support the two signs agree.
  obtain ⟨hT, hsix⟩ := h0
  obtain ⟨-, -, -, -, w⟩ := mem_support_of_threeJ_ne_zero hT
  have ht : IsTriad a b c ∧ IsTriad a e f ∧ IsTriad d b f ∧ IsTriad d e c := by
    by_contra ht
    exact hsix (sixJ_eq_zero_of_not_isTriad ht)
  have l₁ := isTriad_iff_mod_two.1 ht.1
  have l₂ := isTriad_iff_mod_two.1 ht.2.1
  have l₃ := isTriad_iff_mod_two.1 ht.2.2.1
  have hsign : (-1 : ℝ) ^ ((e + f + b + c) / 2) * (-1) ^ ((a + b - c) / 2 + (c - i₃) + b) =
      (-1) ^ (c + i₃ + (a + e + f) / 2) := by
    rw [← pow_add]
    exact neg_one_pow_congr (by simp only [Nat.even_iff]; omega)
  linear_combination Real.sqrt (a + 1) * Real.sqrt (d + 1) * Real.sqrt (c + 1) *
    threeJ a b c i₁ i₂ i₃ * sixJ a b c d e f * hsign

/-! ### Four 3-j symbols -/

/-- **The 6-j symbol from four 3-j symbols** (DLMF 34.4.1), with `m_r = i_r - j_r`,
`m'_r = k_r - l_r` and the sign `(-1)^{Σ (l_r + m'_r)} = (-1)^{k₁ + k₂ + k₃}`:
`{j₁ j₂ j₃; l₁ l₂ l₃} = Σ_{m m'} (-1)^{Σ (l_r + m'_r)} (j₁ j₂ j₃; m₁ m₂ m₃)
(j₁ l₂ l₃; m₁ m'₂ -m'₃) (l₁ j₂ l₃; -m'₁ m₂ m'₃) (l₁ l₂ j₃; m'₁ -m'₂ m₃)`. With an inadmissible
triple both sides are `0`. -/
theorem sixJ_eq_sum_threeJ (a b c d e f : ℕ) :
    sixJ a b c d e f =
      ∑ i₁ ∈ range (a + 1), ∑ i₂ ∈ range (b + 1), ∑ i₃ ∈ range (c + 1),
        ∑ k₁ ∈ range (d + 1), ∑ k₂ ∈ range (e + 1), ∑ k₃ ∈ range (f + 1),
          (-1) ^ (k₁ + k₂ + k₃) * threeJ a b c i₁ i₂ i₃ * threeJ a e f i₁ k₂ (f - k₃) *
            threeJ d b f (d - k₁) i₂ k₃ * threeJ d e c k₁ (e - k₂) i₃ := by
  -- Each summand is `(j₁ j₂ j₃; m₁ m₂ m₃)` times the summand of DLMF 34.5.23.
  have hR : ∀ i₁ i₂ i₃, ∑ k₁ ∈ range (d + 1), ∑ k₂ ∈ range (e + 1), ∑ k₃ ∈ range (f + 1),
      (-1) ^ (k₁ + k₂ + k₃) * threeJ a b c i₁ i₂ i₃ * threeJ a e f i₁ k₂ (f - k₃) *
        threeJ d b f (d - k₁) i₂ k₃ * threeJ d e c k₁ (e - k₂) i₃ =
      threeJ a b c i₁ i₂ i₃ * threeJ a b c i₁ i₂ i₃ * sixJ a b c d e f := fun i₁ i₂ i₃ ↦ by
    rw [mul_assoc, threeJ_mul_sixJ, mul_sum]
    refine sum_congr rfl fun k₁ _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun k₂ _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun k₃ _ ↦ by ring
  rw [sum_congr rfl fun i₁ _ ↦ sum_congr rfl fun i₂ _ ↦ sum_congr rfl fun i₃ _ ↦ hR i₁ i₂ i₃]
  simp only [← sum_mul]
  by_cases ht : IsTriad a b c
  swap
  · rw [sixJ_eq_zero_of_not_isTriad fun h ↦ ht h.1, mul_zero]
  -- By the orthogonality of the 3-j symbols, `Σ_{m₁ m₂} (j₁ j₂ j₃; m₁ m₂ m₃)² = 1 / (2j₃ + 1)`.
  have hm : ∀ i₃ ∈ range (c + 1), ∑ i₁ ∈ range (a + 1), ∑ i₂ ∈ range (b + 1),
      threeJ a b c i₁ i₂ i₃ * threeJ a b c i₁ i₂ i₃ = 1 / ((c : ℝ) + 1) := fun i₃ hi₃ ↦ by
    have h := sum_threeJ_mul_threeJ (d₁ := a) (d₂ := b) (d₃' := c) (i₃' := i₃)
      (Nat.lt_succ_iff.1 (mem_range.1 hi₃))
    rw [ite_eq_left ⟨rfl, rfl, ht⟩] at h
    push_cast at h
    rw [eq_div_iff (by positivity), mul_comm, h]
  rw [sum_comm_cycle, sum_congr rfl hm, sum_const, card_range, nsmul_eq_mul]
  push_cast
  field_simp

end TauCeti.SU2
