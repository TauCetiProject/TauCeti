/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Racah
public import TauCeti.RepresentationTheory.SU2.ClebschGordan.SixJ.Basic
import Mathlib.Tactic.Rify
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Terminating.Transformations
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The 6-j symbols as Racah polynomials

Racah's formula writes the 6-j symbol `{j₁ j₂ j₃; l₁ l₂ l₃}` of `SU(2)` as the product of four
triangle coefficients and a finite alternating sum. This file identifies that sum with a terminating
balanced hypergeometric sum `₄F₃(1)`, and deduces two classical formulas:

* the `₄F₃` form of the 6-j symbol, DLMF 34.4.3;
* the 6-j symbols are, up to explicit factorials and triangle coefficients, the Racah polynomials
  [Vilenkin–Klimyk, §8.5.4, (2)–(5)]:
  `{l₁ l₂ l+l₃-x; l₃ l l₂+l₃-n} = Cₙ Wₓ R_n(λ(x); α, β, γ, δ)` with `α = -2l₃ - 1`,
  `β = -2l₂ - 1`, `γ = -l₁ - l₂ - l₃ - l - 2` and `δ = l₁ + l₂ - l₃ - l`.

As in `TauCeti.SU2.sixJ`, spins are given by their doubles. The constant `C` of
[Vilenkin–Klimyk, §8.5.4, (2)] is corrected here: it has `(2l₃)!` in place of the printed `(2l₂)!`,
and the sign `(-1)^{l₁ + l₂ + l₃ + l}`, which is missing there.

## Main results

* `TauCeti.SU2.sum_racahSummand_eq_terminatingSum`: Racah's sum, with four lower bounds `α_r` and
  three upper bounds `β_s` such that `Σ α_r = Σ β_s`, as a terminating `₄F₃`.
* `TauCeti.SU2.sixJ_eq_terminatingSum`: the `₄F₃` form of the 6-j symbol, DLMF 34.4.3.
* `TauCeti.SU2.sixJ_eq_racahPolynomial`: the 6-j symbols are Racah polynomials.

## Implementation notes

Reversing Racah's sum, `z = β₁ - j`, gives a terminating `₄F₃` in which two of the lower parameters
may be positive integers or nonpositive integers of small absolute value. Whipple's
transformation, in the form without denominators
(`TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer_whipple`), turns it into the `₄F₃` of both
formulas, whose lower rising factorials do not vanish. In
`TauCeti.SU2.sum_racahSummand_eq_terminatingSum` the lower bounds `α₃`, `α₄` may exceed `β₂` and
`β₃`; then Racah's sum is empty and the `₄F₃` vanishes. This is why
`TauCeti.SU2.sixJ_eq_racahPolynomial` needs no admissibility hypothesis.

The `₄F₃` form is `wigner6j_eq_hyp4F3` in `DLMF/WignerSymbols/SixJDefinition.lean` of B. Braams,
`lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>, Apache-2.0), where the spins are rational
numbers; the route by Whipple's cleared transformation is the same. The statement of
`TauCeti.SU2.sixJ_eq_racahPolynomial` has no counterpart there.

## References

* [Vilenkin–Klimyk] N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special
  Functions*, Vol. 1, Kluwer, 1991, §8.5.4, (2)–(5), pp. 552–553.
* NIST *Digital Library of Mathematical Functions*, 34.4.3, <https://dlmf.nist.gov/34.4>, and
  18.26.3, <https://dlmf.nist.gov/18.26>.
* [Edmonds] A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press,
  1957, (6.3.7), p. 99.
-/

public section

namespace TauCeti.SU2

open Finset Polynomial

/-- A summand of Racah's form at `z = β₁ - j`, with `β₁ = α₂ + n`, multiplied by factorials that
do not depend on `j`, is a product of a binomial coefficient and falling factorials. The latter
vanish exactly when `z` is out of bounds. -/
private theorem choose_mul_descFactorial_eq_racahSummand {α₁ α₂ α₃ α₄ n x p q v w j : ℕ}
    (h₁ : α₁ + x = α₂ + n) (h₃ : α₃ + p = α₂ + n) (h₄ : α₄ + q = α₂ + n) (hj : j ≤ n) :
    ((n.choose j * x.descFactorial j * p.descFactorial j * q.descFactorial j *
        (α₂ + n + 1 - j).descFactorial (n - j) * v.descFactorial (n - j) *
        w.descFactorial (n - j) : ℕ) : ℝ) =
      n.factorial * x.factorial * p.factorial * q.factorial * v.factorial * w.factorial /
          (α₂ + 1).factorial *
        ((-1) ^ (α₂ + n - j) *
          racahSummand α₁ α₂ α₃ α₄ (α₂ + n) (α₂ + v) (α₂ + w) (α₂ + n - j)) := by
  rw [racahSummand_def]
  split_ifs with h
  · obtain ⟨hx, _, hp, hq, _, hv, hw⟩ := h
    -- every factorial of the prefactor contains a denominator of the summand
    rw [← Nat.choose_mul_factorial_mul_factorial hj,
      ← Nat.factorial_mul_descFactorial (show j ≤ x by omega),
      ← Nat.factorial_mul_descFactorial (show j ≤ p by omega),
      ← Nat.factorial_mul_descFactorial (show j ≤ q by omega),
      ← Nat.factorial_mul_descFactorial (show n - j ≤ v by omega),
      ← Nat.factorial_mul_descFactorial (show n - j ≤ w by omega),
      show α₂ + n - j + 1 = α₂ + n + 1 - j by omega,
      ← Nat.factorial_mul_descFactorial (show n - j ≤ α₂ + n + 1 - j by omega),
      show α₂ + n + 1 - j - (n - j) = α₂ + 1 by omega,
      show α₂ + n - j - α₁ = x - j by omega, show α₂ + n - j - α₂ = n - j by omega,
      show α₂ + n - j - α₃ = p - j by omega, show α₂ + n - j - α₄ = q - j by omega,
      show α₂ + n - (α₂ + n - j) = j by omega, show α₂ + v - (α₂ + n - j) = v - (n - j) by omega,
      show α₂ + w - (α₂ + n - j) = w - (n - j) by omega]
    push_cast
    rcases neg_one_pow_eq_or ℝ (α₂ + n - j) with hs | hs <;> rw [hs] <;> field_simp
  · rw [mul_zero, mul_zero, Nat.cast_eq_zero]
    have hz {M k : ℕ} (hk : M < k) : M.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.2 hk
    have : x < j ∨ p < j ∨ q < j ∨ v < n - j ∨ w < n - j := by omega
    rcases this with h | h | h | h | h <;> simp [hz h]

/-- Racah's sum in the reversed order `z = β₁ - j`, `β₁ = α₂ + n`, with falling factorials. -/
private theorem sum_descFactorial_eq_sum_racahSummand {α₁ α₂ α₃ α₄ n x p q : ℕ} (v w : ℕ)
    (h₁ : α₁ + x = α₂ + n) (h₃ : α₃ + p = α₂ + n) (h₄ : α₄ + q = α₂ + n) :
    ∑ j ∈ range (n + 1), (-1 : ℝ) ^ (α₂ + n - j) * ((n.choose j * x.descFactorial j *
        p.descFactorial j * q.descFactorial j * (α₂ + n + 1 - j).descFactorial (n - j) *
        v.descFactorial (n - j) * w.descFactorial (n - j) : ℕ) : ℝ) =
      n.factorial * x.factorial * p.factorial * q.factorial * v.factorial * w.factorial /
          (α₂ + 1).factorial *
        ∑ z ∈ range (α₂ + n + 1), racahSummand α₁ α₂ α₃ α₄ (α₂ + n) (α₂ + v) (α₂ + w) z := by
  rw [← sum_range_reflect (fun z ↦ racahSummand α₁ α₂ α₃ α₄ (α₂ + n) (α₂ + v) (α₂ + w) z), mul_sum]
  refine (sum_congr rfl fun j hj ↦ ?_).trans
    (sum_subset (range_subset_range.2 (by omega : n + 1 ≤ α₂ + n + 1)) fun j hj' hj ↦ ?_)
  · rw [choose_mul_descFactorial_eq_racahSummand h₁ h₃ h₄ (Nat.lt_succ_iff.1 (mem_range.1 hj)),
      show α₂ + n + 1 - 1 - j = α₂ + n - j by omega]
    rcases neg_one_pow_eq_or ℝ (α₂ + n - j) with hs | hs <;> rw [hs] <;> ring
  · rw [mem_range] at hj hj'
    rw [racahSummand_def, ite_eq_right (by omega), mul_zero]

/-- Racah's sum as a terminating `₄F₃` with its lower rising factorials of length `n` cleared, in
the differences `n`, `x`, `p`, `q` of `β₁` and the `α_r`, and `t`, `v`, `u`, `w` of `β₂`, `β₃` and
`α₁`, `α₂`. -/
private theorem terminatingSum_mul_prod_eq_sum_racahSummand {α₁ α₂ α₃ α₄ n x p q t u v w : ℕ}
    (hx : α₂ + n = α₁ + x) (hp : α₂ + n = α₃ + p) (hq : α₂ + n = α₄ + q) (ht : α₂ + v = α₁ + t)
    (hu : α₂ + w = α₁ + u) (h : α₁ + α₂ + α₃ + α₄ = α₂ + n + (α₂ + v) + (α₂ + w)) :
    List.terminatingSum [-(n : ℝ), -(x : ℝ), -α₃ - 1, -α₄ - 1]
        [-((α₂ + n + 1 : ℕ) : ℝ), -((n + t : ℕ) : ℝ), -((n + u : ℕ) : ℝ)] n *
      ([-((α₂ + n + 1 : ℕ) : ℝ), -((n + t : ℕ) : ℝ), -((n + u : ℕ) : ℝ)].map
        fun y ↦ (ascPochhammer ℝ n).eval y).prod =
      (-1) ^ α₂ * (n.factorial * x.factorial * p.factorial * q.factorial * v.factorial *
          w.factorial / (α₂ + 1).factorial *
        ∑ z ∈ range (α₂ + n + 1), racahSummand α₁ α₂ α₃ α₄ (α₂ + n) (α₂ + v) (α₂ + w) z) := by
  rw [← sum_descFactorial_eq_sum_racahSummand v w hx.symm hp.symm hq.symm]
  rify at hx hp hq ht hu h
  rw [List.terminatingSum_neg_natCast_cons_mul_prod]
  swap
  · simp [ascPochhammer_eval_neg_natCast_ne_zero (R := ℝ) (show n ≤ α₂ + n + 1 by omega),
      ascPochhammer_eval_neg_natCast_ne_zero (R := ℝ) (show n ≤ n + t by omega),
      ascPochhammer_eval_neg_natCast_ne_zero (R := ℝ) (show n ≤ n + u by omega), -Nat.cast_add]
  -- Whipple's identity, with the parameter `-(α₂ + n + 1)` in the role of the common lower one
  have hW := sum_neg_one_pow_mul_choose_ascPochhammer_whipple (R := ℝ) n (a := -(x : ℝ))
    (b := -α₃ - 1) (c := -α₄ - 1) (d := -((α₂ + n + 1 : ℕ) : ℝ)) (e := -((n + t : ℕ) : ℝ))
    (f := -((n + u : ℕ) : ℝ)) (by push_cast; linarith)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
  rw [hW, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have hdesc (M : ℕ) : (ascPochhammer ℝ (n - j)).eval ((M : ℝ) - (n - j : ℕ) + 1) =
      M.descFactorial (n - j) := by
    rw [← descPochhammer_eval_eq_ascPochhammer, descPochhammer_eval_eq_descFactorial]
  rw [show -((α₂ + n + 1 : ℕ) : ℝ) - (-α₃ - 1) = -(p : ℝ) by push_cast; linarith,
    show -((α₂ + n + 1 : ℕ) : ℝ) - (-α₄ - 1) = -(q : ℝ) by push_cast; linarith,
    show -((α₂ + n + 1 : ℕ) : ℝ) + j = -((α₂ + n + 1 - j : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega)]; ring,
    show -(x : ℝ) - -((n + t : ℕ) : ℝ) - n + 1 + j = (v : ℝ) - (n - j : ℕ) + 1 by
      push_cast [hj]; linarith,
    show -(x : ℝ) - -((n + u : ℕ) : ℝ) - n + 1 + j = (w : ℝ) - (n - j : ℕ) + 1 by
      push_cast [hj]; linarith, hdesc, hdesc, Nat.add_sub_assoc hj, pow_add]
  simp only [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]
  push_cast
  rcases neg_one_pow_eq_or ℝ j with hs | hs <;>
    rcases neg_one_pow_eq_or ℝ α₂ with hs' | hs' <;> rw [hs, hs'] <;> ring

/-- **Racah's sum as a terminating `₄F₃`.** Let the lower bounds `α_r` and the upper bounds `β_s`
of Racah's sum satisfy `α₁ + α₂ + α₃ + α₄ = β₁ + β₂ + β₃`, `α_r ≤ β₁` for all `r`, and
`α₁, α₂ ≤ β₂, β₃`. Then the sum over `z` of
`(-1)^z (z + 1)! / (Π_r (z - α_r)! Π_s (β_s - z)!)` is a quotient of factorials times
`₄F₃(α₂ - β₁, α₁ - β₁, -α₃ - 1, -α₄ - 1; -β₁ - 1, α₁ + α₂ - β₁ - β₂, α₁ + α₂ - β₁ - β₃; 1)`,
summed up to `β₁ - α₂`. If `α₃` or `α₄` exceeds `β₂` or `β₃`, both sides are `0`. -/
theorem sum_racahSummand_eq_terminatingSum {α₁ α₂ α₃ α₄ β₁ β₂ β₃ : ℕ}
    (h : α₁ + α₂ + α₃ + α₄ = β₁ + β₂ + β₃) (h₁₁ : α₁ ≤ β₁) (h₂₁ : α₂ ≤ β₁) (h₃₁ : α₃ ≤ β₁)
    (h₄₁ : α₄ ≤ β₁) (h₁₂ : α₁ ≤ β₂) (h₂₂ : α₂ ≤ β₂) (h₁₃ : α₁ ≤ β₃) (h₂₃ : α₂ ≤ β₃) :
    ∑ z ∈ range (β₁ + 1), racahSummand α₁ α₂ α₃ α₄ β₁ β₂ β₃ z =
      (-1) ^ β₁ * ((β₁ + 1).factorial * (β₁ + β₂ - α₁ - α₂).factorial *
          (β₁ + β₃ - α₁ - α₂).factorial : ℕ) /
        ((β₁ - α₁).factorial * (β₁ - α₂).factorial * (β₁ - α₃).factorial * (β₁ - α₄).factorial *
          (β₂ - α₁).factorial * (β₂ - α₂).factorial * (β₃ - α₁).factorial *
            (β₃ - α₂).factorial : ℕ) *
        List.terminatingSum [(α₂ : ℝ) - β₁, α₁ - β₁, -α₃ - 1, -α₄ - 1]
          [-β₁ - 1, α₁ + α₂ - β₁ - β₂, α₁ + α₂ - β₁ - β₃] (β₁ - α₂) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h₂₁
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le h₂₂
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le h₂₃
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le h₁₁
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le h₃₁
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le h₄₁
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h₁₂
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le h₁₃
  have key := terminatingSum_mul_prod_eq_sum_racahSummand hx hp hq ht hu h
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial] at key
  rw [show (α₂ : ℝ) - (α₂ + n : ℕ) = -n by push_cast; ring,
    show (α₁ : ℝ) - (α₂ + n : ℕ) = -x by rw [hx]; push_cast; ring,
    show -((α₂ + n : ℕ) : ℝ) - 1 = -((α₂ + n + 1 : ℕ) : ℝ) by push_cast; ring,
    show (α₁ : ℝ) + α₂ - (α₂ + n : ℕ) - (α₂ + v : ℕ) = -((n + t : ℕ) : ℝ) by
      rw [ht]; push_cast; ring,
    show (α₁ : ℝ) + α₂ - (α₂ + n : ℕ) - (α₂ + w : ℕ) = -((n + u : ℕ) : ℝ) by
      rw [hu]; push_cast; ring,
    show α₂ + n - α₁ = x by omega, show α₂ + n - α₂ = n by omega, show α₂ + n - α₃ = p by omega,
    show α₂ + n - α₄ = q by omega, show α₂ + v - α₁ = t by omega, show α₂ + v - α₂ = v by omega,
    show α₂ + w - α₁ = u by omega, show α₂ + w - α₂ = w by omega,
    show α₂ + n + (α₂ + v) - α₁ - α₂ = n + t by omega,
    show α₂ + n + (α₂ + w) - α₁ - α₂ = n + u by omega,
    ← Nat.factorial_mul_descFactorial (show n ≤ α₂ + n + 1 by omega),
    ← Nat.factorial_mul_descFactorial (Nat.le_add_right n t),
    ← Nat.factorial_mul_descFactorial (Nat.le_add_right n u),
    show α₂ + n + 1 - n = α₂ + 1 by omega, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
    pow_add]
  push_cast at key ⊢
  field_simp at key ⊢
  rcases neg_one_pow_eq_or ℝ n with hs | hs <;>
    rcases neg_one_pow_eq_or ℝ α₂ with hs' | hs' <;> rw [hs, hs'] at key ⊢ <;> linarith

/-- Racah's sum for the symbol `{l₁ l₂ l+l₃-x; l₃ l l₂+l₃-n}` as a Racah polynomial, with
`S = l₁ + l₂ + l₃ + l`, `T = -l₁ + l₂ + l₃ + l`, `p = l₁ - l₂ - l₃ + l + n` and
`q = l₁ + l₂ - l₃ - l + x`. -/
private theorem sum_racahSummand_eq_racahPolynomial {e₁ e₂ e₃ e x n S T p q : ℕ}
    (hS : e₁ + e₂ + e₃ + e = 2 * S) (hT : S = e₁ + T) (hp : S + n = e₂ + e₃ + p)
    (hq : S + x = e₃ + e + q) (hx : x ≤ e₃) (hn : n ≤ e₃) (hxT : x ≤ T) (hnT : n ≤ T) :
    ∑ z ∈ range (S + 1), racahSummand (S - x) (S - n) (e₂ + e₃ - n) (e₃ + e - x) S
        (S + T - x - n) (S + e₃ - x - n) z =
      (-1) ^ S * ((S + 1).factorial * T.factorial * e₃.factorial : ℕ) /
          (x.factorial * n.factorial * p.factorial * q.factorial * (T - n).factorial *
            (T - x).factorial * (e₃ - n).factorial * (e₃ - x).factorial : ℕ) *
        racahPolynomial n (-(e₃ : ℝ) - 1) (-(e₂ : ℝ) - 1) (-(S : ℝ) - 2) (S - e₃ - e) x := by
  rw [sum_racahSummand_eq_terminatingSum (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega), racahPolynomial_def]
  have hlist (n : ℕ) (a b c d a' b' c' : ℝ) : List.terminatingSum [a, b, c, d] [a', b', c'] n =
      List.terminatingSum [a, c, b, d] [c', b', a'] n :=
    List.Perm.terminatingSum_eq (.cons _ (.swap ..)) ((List.reverse_perm [c', b', a'])) n
  rw [hlist, show S + (S + T - x - n) - (S - x) - (S - n) = T by omega,
    show S + (S + e₃ - x - n) - (S - x) - (S - n) = e₃ by omega, show S - (S - x) = x by omega,
    show S - (S - n) = n by omega, show S - (e₂ + e₃ - n) = p by omega,
    show S - (e₃ + e - x) = q by omega, show S + T - x - n - (S - x) = T - n by omega,
    show S + T - x - n - (S - n) = T - x by omega,
    show S + e₃ - x - n - (S - x) = e₃ - n by omega,
    show S + e₃ - x - n - (S - n) = e₃ - x by omega]
  have h₁ : x ≤ S := by omega
  have h₂ : n ≤ S := by omega
  have h₃ : x ≤ S + T := by omega
  have h₄ : n ≤ S + T - x := by omega
  have h₅ : x ≤ S + e₃ := by omega
  have h₆ : n ≤ S + e₃ - x := by omega
  have h₇ : n ≤ e₂ + e₃ := by omega
  have h₈ : x ≤ e₃ + e := by omega
  rify at hS hT
  congr 1
  congr 1 <;> simp only [List.cons.injEq, and_true] <;> constructorm* _ ∧ _ <;>
    push_cast [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈] <;> linarith

/-- **6-j symbols are Racah polynomials** [Vilenkin–Klimyk, §8.5.4, (2)–(5)], with the constant `C`
of (2) corrected. For the doubled spins `(e₁, e₂, e₃, e) = 2(l₁, l₂, l₃, l)` of integral half sum,
and `x`, `n` such that the arguments of the factorials below are nonnegative,
`{l₁ l₂ l+l₃-x; l₃ l l₂+l₃-n} = Cₙ Wₓ R_n(λ(x); α, β, γ, δ)` with
`α = -2l₃ - 1`, `β = -2l₂ - 1`, `γ = -l₁ - l₂ - l₃ - l - 2`, `δ = l₁ + l₂ - l₃ - l`,
`Cₙ = (-1)^{l₁+l₂+l₃+l} Δ(l₁, l, l₂+l₃-n) Δ(l₂, l₃, l₂+l₃-n) (l₂-l₁+l₃+l)! (l₁+l₂+l₃+l+1)!
(2l₃)! / ((l₁-l₂-l₃+l+n)! (l-l₁+l₂+l₃-n)! (2l₃-n)! n!)` and
`Wₓ = Δ(l₃, l, l+l₃-x) Δ(l₁, l₂, l+l₃-x) / ((2l₃-x)! x! (l₁+l₂-l₃-l+x)! (l₂-l₁+l₃+l-x)!)`.
The four triples of the symbol need not be admissible: if one is not, both sides are `0`. In that
case `l + l₃ - x` or `l₂ + l₃ - n` may be negative; the natural subtractions replace it by `0`. -/
theorem sixJ_eq_racahPolynomial {e₁ e₂ e₃ e x n : ℕ} (hpar : Even (e₁ + e₂ + e₃ + e))
    (hx : x ≤ e₃) (hn : n ≤ e₃) (hx₁ : e₃ + e ≤ e₁ + e₂ + 2 * x)
    (hx₂ : e₁ + 2 * x ≤ e₂ + e₃ + e) (hn₁ : e₂ + e₃ ≤ e₁ + e + 2 * n)
    (hn₂ : e₁ + 2 * n ≤ e + e₂ + e₃) :
    sixJ e₁ e₂ (e + e₃ - 2 * x) e₃ e (e₂ + e₃ - 2 * n) =
      (-1) ^ ((e₁ + e₂ + e₃ + e) / 2) *
        triangleCoefficient e₁ e (e₂ + e₃ - 2 * n) * triangleCoefficient e₂ e₃ (e₂ + e₃ - 2 * n) *
        (((e₂ + e₃ + e - e₁) / 2).factorial * ((e₁ + e₂ + e₃ + e) / 2 + 1).factorial *
          e₃.factorial : ℕ) /
        (((e₁ + e + 2 * n - e₂ - e₃) / 2).factorial * ((e + e₂ + e₃ - e₁ - 2 * n) / 2).factorial *
          (e₃ - n).factorial * n.factorial : ℕ) *
      (triangleCoefficient e₃ e (e + e₃ - 2 * x) * triangleCoefficient e₁ e₂ (e + e₃ - 2 * x) /
        (((e₃ - x).factorial * x.factorial * ((e₁ + e₂ + 2 * x - e₃ - e) / 2).factorial *
          ((e₂ + e₃ + e - e₁ - 2 * x) / 2).factorial : ℕ) : ℝ)) *
      racahPolynomial n (-(e₃ : ℝ) - 1) (-(e₂ : ℝ) - 1) (-((e₁ + e₂ + e₃ + e : ℕ) : ℝ) / 2 - 2)
        (((e₁ + e₂ : ℕ) : ℝ) / 2 - ((e₃ + e : ℕ) : ℝ) / 2) x := by
  obtain ⟨S, hS⟩ := hpar.two_dvd
  obtain ⟨T, hT⟩ := Nat.exists_eq_add_of_le (show e₁ ≤ S by omega)
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le (show e₂ + e₃ ≤ S + n by omega)
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (show e₃ + e ≤ S + x by omega)
  have hsum := sum_racahSummand_eq_racahPolynomial hS hT hp hq hx hn (by omega) (by omega)
  have hsix : sixJ e₁ e₂ (e + e₃ - 2 * x) e₃ e (e₂ + e₃ - 2 * n) =
      triangleCoefficient e₁ e₂ (e + e₃ - 2 * x) * triangleCoefficient e₁ e (e₂ + e₃ - 2 * n) *
        triangleCoefficient e₂ e₃ (e₂ + e₃ - 2 * n) * triangleCoefficient e₃ e (e + e₃ - 2 * x) *
        ∑ z ∈ range (S + 1), racahSummand (S - x) (S - n) (e₂ + e₃ - n) (e₃ + e - x) S
          (S + T - x - n) (S + e₃ - x - n) z := by
    by_cases h : 2 * x ≤ e + e₃ ∧ 2 * n ≤ e₂ + e₃
    · rw [triangleCoefficient_comm e₂ e₃]
      exact sixJ_eq_mul_sum_racahSummand (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) S.lt_succ_self
    · -- here `e < x` or `e₂ < n`: a triple of the symbol is inadmissible and no index contributes
      rw [sixJ_eq_zero_of_not_isTriad (by simp only [isTriad_iff_mod_two]; omega),
        sum_eq_zero fun z _ ↦ ?_, mul_zero]
      rw [racahSummand_def, ite_eq_right (by omega)]
  have hγ : -((e₁ + e₂ + e₃ + e : ℕ) : ℝ) / 2 - 2 = -(S : ℝ) - 2 := by
    rw [hS]; push_cast; ring
  have hδ : ((e₁ + e₂ : ℕ) : ℝ) / 2 - ((e₃ + e : ℕ) : ℝ) / 2 = S - e₃ - e := by
    rify at hS; push_cast; linarith
  rw [hsix, hsum, hγ, hδ, show (e₁ + e₂ + e₃ + e) / 2 = S by omega,
    show (e₂ + e₃ + e - e₁) / 2 = T by omega, show (e₁ + e + 2 * n - e₂ - e₃) / 2 = p by omega,
    show (e + e₂ + e₃ - e₁ - 2 * n) / 2 = T - n by omega,
    show (e₁ + e₂ + 2 * x - e₃ - e) / 2 = q by omega,
    show (e₂ + e₃ + e - e₁ - 2 * x) / 2 = T - x by omega]
  push_cast
  field_simp

/-- **The `₄F₃` form of the 6-j symbol**, DLMF 34.4.3. If the four triples of
`{j₁ j₂ j₃; l₁ l₂ l₃}` are admissible, it is `(-1)^{j₁+j₃+l₁+l₃}` times
`Δ(j₁ j₂ j₃) Δ(l₁ j₂ l₃) (j₁-j₂+l₁+l₂)! (-j₂+j₃+l₂+l₃)! (j₁+j₃+l₁+l₃+1)!`, divided by
`Δ(j₁ l₂ l₃) Δ(l₁ l₂ j₃) (j₁-j₂+j₃)! (-j₂+l₁+l₃)! (j₁+l₂+l₃+1)! (j₃+l₁+l₂+1)!`, times
`₄F₃(-j₁+j₂-j₃, j₂-l₁-l₃, -j₁-l₂-l₃-1, -j₃-l₁-l₂-1; -j₁+j₂-l₁-l₂, j₂-j₃-l₂-l₃, -j₁-j₃-l₁-l₃-1; 1)`,
summed up to `j₁ - j₂ + j₃`. The doubled spins are `(a, b, c, d, e, f) = 2(j₁, j₂, j₃, l₁, l₂, l₃)`;
the denominators of the sum do not vanish. -/
theorem sixJ_eq_terminatingSum {a b c d e f : ℕ} (h₁ : IsTriad a b c) (h₂ : IsTriad a e f)
    (h₃ : IsTriad d b f) (h₄ : IsTriad d e c) :
    sixJ a b c d e f =
      (-1) ^ ((a + c + d + f) / 2) * (triangleCoefficient a b c * triangleCoefficient d b f *
          (((a + d + e - b) / 2).factorial * ((c + e + f - b) / 2).factorial *
            ((a + c + d + f) / 2 + 1).factorial : ℕ)) /
        (triangleCoefficient a e f * triangleCoefficient d e c *
          (((a + c - b) / 2).factorial * ((d + f - b) / 2).factorial *
            ((a + e + f) / 2 + 1).factorial * ((d + e + c) / 2 + 1).factorial : ℕ)) *
        List.terminatingSum [((b : ℝ) - a - c) / 2, (b - d - f) / 2, -(a + e + f) / 2 - 1,
            -(d + e + c) / 2 - 1]
          [(b - a - d - e) / 2, (b - c - e - f) / 2, -(a + c + d + f) / 2 - 1]
          ((a + c - b) / 2) := by
  obtain ⟨_, _, _, h₁⟩ := isTriad_iff_mod_two.1 h₁
  obtain ⟨_, _, _, h₂⟩ := isTriad_iff_mod_two.1 h₂
  obtain ⟨_, _, _, h₃⟩ := isTriad_iff_mod_two.1 h₃
  obtain ⟨_, _, _, h₄⟩ := isTriad_iff_mod_two.1 h₄
  obtain ⟨A₁, hA₁⟩ := Nat.dvd_of_mod_eq_zero h₁
  obtain ⟨A₂, hA₂⟩ := Nat.dvd_of_mod_eq_zero h₂
  obtain ⟨A₃, hA₃⟩ := Nat.dvd_of_mod_eq_zero h₃
  obtain ⟨A₄, hA₄⟩ := Nat.dvd_of_mod_eq_zero h₄
  obtain ⟨B₁, hB₁⟩ : ∃ B, a + b + d + e = 2 * B := ⟨(a + b + d + e) / 2, by omega⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B, b + c + e + f = 2 * B := ⟨(b + c + e + f) / 2, by omega⟩
  obtain ⟨B₃, hB₃⟩ : ∃ B, c + a + f + d = 2 * B := ⟨(c + a + f + d) / 2, by omega⟩
  have hsum := sum_racahSummand_eq_terminatingSum (α₁ := A₁) (α₂ := A₃) (α₃ := A₄) (α₄ := A₂)
    (β₁ := B₃) (β₂ := B₁) (β₃ := B₂) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  rw [← sixJ_cycle_columns c a b f d e, sixJ_eq_mul_sum_racahSummand (α₁ := A₁) (α₂ := A₄)
    (α₃ := A₂) (α₄ := A₃) (β₁ := B₃) (β₂ := B₁) (β₃ := B₂) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) B₃.lt_succ_self,
    sum_congr rfl fun z _ ↦ (racahSummand_cycle_lower A₁ A₃ A₄ A₂ B₃ B₁ B₂ z), hsum]
  have hsq₂ := sq_triangleCoefficient_of_eq (d₁ := a) (d₂ := e) (d₃ := f) (x := B₁ - A₃)
    (y := B₃ - A₄) (z := B₂ - A₁) (s := A₂) (by omega) (by omega) (by omega) (by omega)
  have hsq₄ := sq_triangleCoefficient_of_eq (d₁ := d) (d₂ := e) (d₃ := c) (x := B₁ - A₁)
    (y := B₃ - A₂) (z := B₂ - A₃) (s := A₄) (by omega) (by omega) (by omega) (by omega)
  have hlist (n : ℕ) (a b c d a' b' c' : ℝ) : List.terminatingSum [a, b, c, d] [a', b', c'] n =
      List.terminatingSum [a, b, d, c] [b', c', a'] n :=
    List.Perm.terminatingSum_eq (.cons _ (.cons _ (.swap ..)))
      (List.perm_append_comm (l₁ := [a'])) n
  rw [hlist, show (a + c + d + f) / 2 = B₃ by omega, show (a + c - b) / 2 = B₃ - A₃ by omega,
    show (d + f - b) / 2 = B₃ - A₁ by omega, show (a + e + f) / 2 = A₂ by omega,
    show (d + e + c) / 2 = A₄ by omega, show (a + d + e - b) / 2 = B₃ + B₁ - A₁ - A₃ by omega,
    show (c + e + f - b) / 2 = B₃ + B₂ - A₁ - A₃ by omega, ← mul_assoc]
  congr 1
  · rw [triangleCoefficient_rotate c a b, triangleCoefficient_rotate c d e,
      triangleCoefficient_rotate f a e, triangleCoefficient_rotate f d b,
      eq_div_iff (mul_ne_zero (mul_ne_zero (triangleCoefficient_pos ..).ne'
        (triangleCoefficient_pos ..).ne') (by positivity))]
    rw [show ∀ s t u v x y : ℝ, s * v * u * t * x * (u * v * y) = s * t * x * y * (u ^ 2 * v ^ 2)
      from fun _ _ _ _ _ _ ↦ by ring, hsq₂, hsq₄]
    push_cast
    field_simp
  · rify at hA₁ hA₂ hA₃ hA₄ hB₁ hB₂ hB₃
    congr 1 <;> simp only [List.cons.injEq, and_true] <;> constructorm* _ ∧ _ <;> linarith

end TauCeti.SU2
