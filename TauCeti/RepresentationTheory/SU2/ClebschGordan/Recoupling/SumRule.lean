/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.ClebschGordan.Recoupling.SixJ
import TauCeti.Algebra.Ring.Parity

/-!
# The Racah sum rule

* `TauCeti.SU2.sum_sixJ_racah`: **the Racah sum rule** [Edmonds, (6.2.11)]; DLMF 34.5.15,
  `Σ_j (-1)^{j + j' + j''} (2j + 1) {j₁ j₂ j; j₃ j₄ j'} {j₁ j₂ j; j₄ j₃ j''} =
  {j₁ j₄ j'; j₂ j₃ j''}`, the sum over all `j ≤ j₁ + j₂`. In Lean the spins are doubled,
  `(a, b, c, d, e, f) = 2(j₁, j₂, j₃, j₄, j', j'')` and `x = 2j`, so the weight `2j + 1` is
  `x + 1`. The sign is written `(-1)^{(x + e + f)/2}`, which is `(-1)^{j + j' + j''}` wherever a
  term is nonzero. The rule has no hypotheses. If one of the triples `(j₁ j₄ j')`, `(j₂ j₃ j')`,
  `(j₁ j₃ j'')`, `(j₂ j₄ j'')` is inadmissible, every term of both sides is `0`.

## Proof

The rule compares two recouplings of the three spins `j₄, j₁, j₂` of total spin `j₃`
[Edmonds, §6.1]. The coupled vector `|(j₄ j₁) j', j₂; j₃ m₃⟩` is paired with
`|(j₄ j₂) j'', j₁; j₃ m₃⟩` in the product basis in two ways, at `m₃ = j₃`.

* Directly. Exchanging `j₄` and `j₁` in the first vector (`TauCeti.SU2.coupledLeftCoeff_swap`),
  and `j''` and `j₁` in the outer coupling of the second
  (`TauCeti.SU2.coupledLeftCoeff_eq_coupledRightCoeff_swap`), changes each by a sign. The two
  vectors become the left and the right coupled vectors of the spins `(j₁, j₄, j₂)`, whose inner
  product is the recoupling coefficient `((j₁ j₄) j', j₂; j₃ m₃ | j₁, (j₄ j₂) j''; j₃ m₃)`.
* Through the intermediate coupling `j₄, (j₁ j₂) j`. The recoupling expansion
  `TauCeti.SU2.sum_recouplingCoefficient_mul_coupledRightCoeff` writes the first vector in the
  right coupled vectors `|j₄, (j₁ j₂) j; j₃ m₃⟩`. Exchanging `j₁` and `j₂` in their inner coupling
  (`TauCeti.SU2.coupledRightCoeff_swap`) makes each of them, up to a sign, a right coupled vector
  of the spins `(j₄, j₂, j₁)`, and its
  inner product with the second vector is a recoupling coefficient of these spins.

By the recoupling theorem `TauCeti.SU2.recouplingCoefficient_eq_sixJ`, the direct pairing is
`±√((2j' + 1)(2j'' + 1)) {j₁ j₄ j'; j₂ j₃ j''}`, and the term `j` of the other one is
`±√((2j' + 1)(2j'' + 1)) (2j + 1) {j₄ j₁ j'; j₂ j₃ j} {j₄ j₂ j''; j₁ j₃ j}`. The symmetries of the
6-j symbol bring these symbols to `{j₁ j₂ j; j₃ j₄ j'}` and `{j₁ j₂ j; j₄ j₃ j''}`. Wherever both
are nonzero, all their triples are admissible and the signs combine to `(-1)^{j + j' + j''}`.
The common factor `√((2j' + 1)(2j'' + 1))` is positive and cancels.

## Prior formalizations

The statement of `TauCeti.SU2.sum_sixJ_racah`, with this name, follows the prior formalization
lean-SFVK of B. J. Braams (<https://github.com/bjbraams/lean-SFVK>, Apache-2.0), commit `2a512fe`,
file `SFVK/ClebschGordan/SixJ.lean`, where it is stated without proof.

lean-DLMF of B. J. Braams (<https://github.com/bjbraams/lean-DLMF>, Apache-2.0), commit `6f46232`,
file `DLMF/WignerSymbols/SixJ.lean`, proves the rule for rational spins, also without hypotheses,
as `wigner6j_sum_rule`. There both sides are multiplied by a 3-j symbol. On the left, DLMF 34.5.23
expands each product of a 3-j and a 6-j symbol into a sum of products of three 3-j symbols, twice,
and the orthogonality of the 3-j symbols collapses the sum over `j`. The result is the expansion
of the right side by DLMF 34.5.23, and `Σ (3-j symbol)² = 1` removes the 3-j factor. Both proofs
rest on the completeness of the coupled basis of two spins. This file uses it through the
recoupling expansion and the recoupling theorem, and uses neither DLMF 34.5.23 nor the 3-j symbol.

## References

* [Edmonds] A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press,
  1957, §6.1 and (6.2.11), p. 96.
* NIST Digital Library of Mathematical Functions, (34.5.15), <https://dlmf.nist.gov/34.5.E15>.
-/

public section

namespace TauCeti.SU2

open Finset

/-- **Exchange of the first two spins.** The inner product of the coupled vectors
`|(j₁ j₂) j₁₂, j₃; J M⟩` and `|(j₁ j₃) j₁₃, j₂; J M⟩` is, up to a sign, the recoupling coefficient
`((j₂ j₁) j₁₂, j₃; J M | j₂, (j₁ j₃) j₁₃; J M)`. -/
private theorem sum_coupledLeftCoeff_mul_coupledLeftCoeff_swap (a b c e g D I : ℕ) :
    ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1),
        coupledLeftCoeff a b c e D I p q r * coupledLeftCoeff a c b g D I p r q =
      (-1) ^ ((a + b - e) / 2 + (g + b - D) / 2) * recouplingCoefficient b a c e g D I := by
  -- Exchange `j₁` and `j₂` in the first vector, and `j₁₃` and `j₂` in the second.
  rw [recouplingCoefficient_eq_sum, sum_comm (s := range (b + 1)) (t := range (a + 1))]
  simp only [coupledLeftCoeff_swap a b c e D I,
    coupledLeftCoeff_eq_coupledRightCoeff_swap a c b g D I, mul_sum, pow_add]
  exact sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ sum_congr rfl fun r _ ↦ by ring

/-- **The same inner product, through the intermediate coupling** `j₁, (j₂ j₃) j₂₃`. The inner
product of `|(j₁ j₂) j₁₂, j₃; J M⟩` and `|(j₁ j₃) j₁₃, j₂; J M⟩` is
`Σ_{j₂₃} (-1)^{j₂ + j₃ - j₂₃} ((j₁ j₂) j₁₂, j₃; J M | j₁, (j₂ j₃) j₂₃; J M)
((j₁ j₃) j₁₃, j₂; J M | j₁, (j₃ j₂) j₂₃; J M)`. -/
private theorem sum_coupledLeftCoeff_mul_coupledLeftCoeff_swap_eq_sum (a b c e g D I : ℕ) :
    ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1),
        coupledLeftCoeff a b c e D I p q r * coupledLeftCoeff a c b g D I p r q =
      ∑ f ∈ range (b + c + 1), (-1) ^ ((b + c - f) / 2) *
        recouplingCoefficient a b c e f D I * recouplingCoefficient a c b g f D I := by
  -- Expand the first vector in the right coupled vectors, exchange `j₂` and `j₃` in their inner
  -- coupling, then move the sum over `j₂₃` outside.
  calc _ = ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1),
        ∑ f ∈ range (b + c + 1), (-1) ^ ((b + c - f) / 2) * recouplingCoefficient a b c e f D I *
          (coupledLeftCoeff a c b g D I p r q * coupledRightCoeff a c b f D I p r q) := by
        refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ sum_congr rfl fun r _ ↦ ?_
        rw [← sum_recouplingCoefficient_mul_coupledRightCoeff, sum_mul]
        exact sum_congr rfl fun f _ ↦ by rw [coupledRightCoeff_swap a b c f]; ring
    _ = ∑ f ∈ range (b + c + 1), ∑ p ∈ range (a + 1), ∑ r ∈ range (c + 1),
        ∑ q ∈ range (b + 1), (-1) ^ ((b + c - f) / 2) * recouplingCoefficient a b c e f D I *
          (coupledLeftCoeff a c b g D I p r q * coupledRightCoeff a c b f D I p r q) := by
        simp_rw [sum_comm (s := range (c + 1)) (t := range (b + c + 1)),
          sum_comm (s := range (b + 1)) (t := range (b + c + 1)),
          sum_comm (s := range (a + 1)) (t := range (b + c + 1)),
          sum_comm (s := range (b + 1)) (t := range (c + 1))]
    _ = _ := by simp only [recouplingCoefficient_eq_sum a c b g _ D I, mul_sum]

/-- A term of the sum over the intermediate coupling `j = x / 2`, for the spins `(j₄, j₁, j₂)` of
total spin `j₃`: by the recoupling theorem it is `±√((2j' + 1)(2j'' + 1))` times the term `j` of
the Racah sum rule. -/
private theorem neg_one_pow_mul_recouplingCoefficient_mul_recouplingCoefficient
    (a b c d e f x : ℕ) :
    (-1) ^ ((a + b - x) / 2) * recouplingCoefficient d a b e x c c *
        recouplingCoefficient d b a f x c c =
      (-1) ^ ((d + a - e) / 2 + (f + a - c) / 2) * (-1) ^ ((a + d + b + c) / 2) *
        Real.sqrt ((e + 1) * (f + 1)) *
        ((-1) ^ ((x + e + f) / 2) * ((x + 1 : ℕ) : ℝ) * sixJ a b x c d e * sixJ a b x d c f) := by
  have h₆ : sixJ d a e b c x = sixJ a b x c d e :=
    (sixJ_swap_columns d a e b c x).trans <| (sixJ_cycle_columns a d e c b x).trans <|
      (sixJ_swap_rows d e a b x c).trans <| (sixJ_cycle_columns b x a d e c).trans <|
        sixJ_cycle_columns x a b e c d
  have h₆' : sixJ d b f a c x = sixJ a b x d c f :=
    (sixJ_cycle_columns d b f a c x).trans <| (sixJ_cycle_columns b f d c x a).trans <|
      (sixJ_swap_rows f d b x a c).trans <| sixJ_cycle_columns x a b f d c
  rw [recouplingCoefficient_eq_sixJ _ _ _ _ _ _ le_rfl,
    recouplingCoefficient_eq_sixJ _ _ _ _ _ _ le_rfl, h₆, h₆']
  by_cases h₁ : IsTriad a b x ∧ IsTriad a d e ∧ IsTriad c b e ∧ IsTriad c d x
  swap
  · rw [sixJ_eq_zero_of_not_isTriad h₁]
    ring
  by_cases h₂ : IsTriad a b x ∧ IsTriad a c f ∧ IsTriad d b f ∧ IsTriad d c x
  swap
  · rw [sixJ_eq_zero_of_not_isTriad h₂]
    ring
  simp only [isTriad_iff_mod_two] at h₁ h₂
  -- On the support the signs combine to `(-1)^{(x + e + f)/2}`, the squared sign of the
  -- recoupling theorem is `1`, and the square roots combine to `√((e + 1)(f + 1)) (x + 1)`.
  rw [show d + b + a + c = d + a + b + c by ring, show a + d + b + c = d + a + b + c by ring]
  have hsign : (-1 : ℝ) ^ ((a + b - x) / 2) = (-1) ^ ((d + a - e) / 2 + (f + a - c) / 2) *
      (-1) ^ ((d + a + b + c) / 2) * (-1) ^ ((x + e + f) / 2) := by
    simp only [← pow_add]
    exact neg_one_pow_congr (by simp only [Nat.even_iff]; omega)
  have hS := neg_one_pow_mul_neg_one_pow (α := ℝ) ((d + a + b + c) / 2)
  have hsqrt : Real.sqrt ((e + 1) * (x + 1)) * Real.sqrt ((f + 1) * (x + 1)) =
      Real.sqrt ((e + 1) * (f + 1)) * ((x + 1 : ℕ) : ℝ) := by
    rw [← Real.sqrt_mul (by positivity), Nat.cast_add_one,
      show ((e : ℝ) + 1) * (x + 1) * ((f + 1) * (x + 1)) = (e + 1) * (f + 1) * (x + 1) ^ 2 by
        ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hsign]
  calc _ = (-1) ^ ((d + a - e) / 2 + (f + a - c) / 2) * (-1) ^ ((x + e + f) / 2) *
        ((-1) ^ ((d + a + b + c) / 2) * (-1) ^ ((d + a + b + c) / 2)) *
        (-1) ^ ((d + a + b + c) / 2) *
        (Real.sqrt ((e + 1) * (x + 1)) * Real.sqrt ((f + 1) * (x + 1))) *
        sixJ a b x c d e * sixJ a b x d c f := by ring
    _ = _ := by
      rw [hS, hsqrt]
      ring

/-- **The Racah sum rule** [Edmonds, (6.2.11)]; DLMF 34.5.15:
`Σ_j (-1)^{j + j' + j''} (2j + 1) {j₁ j₂ j; j₃ j₄ j'} {j₁ j₂ j; j₄ j₃ j''} = {j₁ j₄ j'; j₂ j₃ j''}`,
the sum over all `j ≤ j₁ + j₂`, for the doubled spins
`(a, b, c, d, e, f) = 2(j₁, j₂, j₃, j₄, j', j'')` and `x = 2j`. The weight `2j + 1` is `x + 1`, and
the sign is written `(-1)^{(x + e + f)/2}`, which is `(-1)^{j + j' + j''}` wherever a term is
nonzero. If one of the triples `(j₁ j₄ j')`, `(j₂ j₃ j')`, `(j₁ j₃ j'')`, `(j₂ j₄ j'')` is
inadmissible, every term of both sides is `0`. -/
theorem sum_sixJ_racah (a b c d e f : ℕ) :
    ∑ x ∈ Finset.range (a + b + 1),
        (-1) ^ ((x + e + f) / 2) * ((x + 1 : ℕ) : ℝ) * sixJ a b x c d e * sixJ a b x d c f =
      sixJ a d e b c f := by
  -- Pair `|(j₄ j₁) j', j₂; j₃ j₃⟩` with `|(j₄ j₂) j'', j₁; j₃ j₃⟩` in the two ways, and write
  -- each recoupling coefficient as a 6-j symbol.
  have key := (sum_coupledLeftCoeff_mul_coupledLeftCoeff_swap d a b e f c c).symm.trans
    (sum_coupledLeftCoeff_mul_coupledLeftCoeff_swap_eq_sum d a b e f c c)
  rw [recouplingCoefficient_eq_sixJ _ _ _ _ _ _ le_rfl, sum_congr rfl fun x _ ↦
    neg_one_pow_mul_recouplingCoefficient_mul_recouplingCoefficient a b c d e f x,
    ← mul_sum] at key
  -- Cancel the common factor `±√((e + 1)(f + 1))`.
  have h₀ : (-1 : ℝ) ^ ((d + a - e) / 2 + (f + a - c) / 2) * (-1) ^ ((a + d + b + c) / 2) *
      Real.sqrt ((e + 1) * (f + 1)) ≠ 0 :=
    mul_ne_zero (by simp) (Real.sqrt_pos.2 (by positivity)).ne'
  refine mul_left_cancel₀ h₀ (key.symm.trans ?_)
  ring

end TauCeti.SU2
