/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Terminating.Basic
public import TauCeti.RepresentationTheory.SU2.ClebschGordan.ThreeJ.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Parity
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Terminating.Transformations
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The 3-j symbol as a terminating hypergeometric series

Racah's single sum for the 3-j symbol (`TauCeti.SU2.threeJ_eq_racahSum`, DLMF 34.2.4) is a
terminating `₃F₂` of unit argument (DLMF 34.2.6):

`(j₁ j₂ j₃; m₁ m₂ m₃) = (-1)^{j₂ - m₁ + m₃} (j₁ + j₂ + m₃)! (j₂ + j₃ - m₁)! /
(Δ(j₁ j₂ j₃) (j₁ + j₂ + j₃ + 1)!) · √((j₁ + m₁)! (j₃ - m₃)! /
((j₁ - m₁)! (j₂ + m₂)! (j₂ - m₂)! (j₃ + m₃)!)) ·
₃F₂(-j₁ - j₂ - j₃ - 1, -j₁ + m₁, -j₃ - m₃; -j₁ - j₂ - m₃, -j₂ - j₃ + m₁; 1)`,

the series being the terminating sum `List.terminatingSum`, cut off at `j₁ - m₁`. Reflecting the
summation index of Racah's sum gives a cleared terminating `₃F₂(-α, -γ, -A₂; β - α + 1, A₁ - α + 1)`
(with `α = j₁ - m₁`, `β = j₂ + m₂`, `γ = j₃ + m₃`, `A₁ = j₁ + j₂ - j₃`, `A₂ = j₁ - j₂ + j₃`), whose
lower parameters may make Pochhammer symbols vanish; one Sheppard transformation in cleared form
(`TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer_sheppard`) turns it into the series above,
whose lower parameters are nonpositive integers at most `-α`.

Applied after a cyclic permutation of the columns, the series has one or two terms for `j₃ = 1`,
which gives the explicit values DLMF 34.3.2–34.3.3.

## Conventions

As in `TauCeti.SU2.threeJ`, the spin `j_r = d_r / 2` is given by its double `d_r : ℕ` and the
magnetic quantum number `m_r = i_r - d_r / 2` by its index `i_r ≤ d_r`.

## Main results

* `TauCeti.SU2.threeJ_eq_terminatingSum`: the 3-j symbol as a terminating `₃F₂(1)`
  (DLMF 34.2.6).
* `TauCeti.SU2.threeJ_spin_one_zero`: `(j j 1; m -m 0) = (-1)^{j - m} 2m / √(2j (2j + 1) (2j + 2))`
  (DLMF 34.3.2).
* `TauCeti.SU2.threeJ_spin_one_one`:
  `(j j 1; m -m-1 1) = (-1)^{j - m} √(2 (j - m) (j + m + 1) / (2j (2j + 1) (2j + 2)))`
  (DLMF 34.3.3).

## References

* NIST Digital Library of Mathematical Functions, §34.2, (34.2.6), and §34.3, (34.3.2)–(34.3.3),
  <https://dlmf.nist.gov/34>.
* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §8.3.1, p. 517.

The statements follow the prior formalization lean-DLMF of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), files `DLMF/WignerSymbols/ThreeJSymmetric.lean`
(`wigner3j_eq_matrixHypergeometric3F2`) and `DLMF/WignerSymbols/ThreeJ.lean`
(`wigner3j_j_j_one_zero`, `wigner3j_j_j_one_one`), translated to doubled spins; the proofs here
are new: one Sheppard transformation for the ₃F₂ form, and the ₃F₂ form for the values.
-/

public section

noncomputable section

namespace TauCeti.SU2

open Finset

/-- The summand of the cleared reflected Racah series: at `k ≤ α = j₁ - m₁`, with `s = α - k`,
`(-1)^k C(α, k) (-γ)ₖ (-A₂)ₖ (A₁ - α + 1 + k)ₛ (β - α + 1 + k)ₛ` is `(-1)^α α! γ! A₂! β! A₁!` times
the summand of Racah's formula at `s`, `β = j₂ + m₂`, `γ = j₃ + m₃`,
`A₁ = j₁ + j₂ - j₃` and `A₂ = j₁ - j₂ + j₃`. -/
private theorem neg_one_pow_mul_choose_mul_ascPochhammer {d₁ d₂ d₃ i₁ i₂ i₃ k : ℕ}
    (h : IsTriad d₁ d₂ d₃) (h₁ : i₁ ≤ d₁) (h₂ : i₂ ≤ d₂) (hm : 2 * (i₁ + i₂ + i₃) = d₁ + d₂ + d₃)
    (hk : k ≤ d₁ - i₁) :
    (-1) ^ k * ((d₁ - i₁).choose k : ℝ) * (ascPochhammer ℝ k).eval (-(i₃ : ℝ)) *
        (ascPochhammer ℝ k).eval (-(((d₁ + d₃ - d₂) / 2 : ℕ) : ℝ)) *
        (ascPochhammer ℝ (d₁ - i₁ - k)).eval
          ((((d₁ + d₂ - d₃) / 2 : ℕ) : ℝ) - ((d₁ - i₁ : ℕ) : ℝ) + 1 + k) *
        (ascPochhammer ℝ (d₁ - i₁ - k)).eval ((i₂ : ℝ) - ((d₁ - i₁ : ℕ) : ℝ) + 1 + k) =
      (-1) ^ (d₁ - i₁) * (((d₁ - i₁).factorial * i₃.factorial * ((d₁ + d₃ - d₂) / 2).factorial *
          i₂.factorial * ((d₁ + d₂ - d₃) / 2).factorial : ℕ) : ℝ) *
        (if d₁ - i₁ - k ≤ (d₁ + d₂ - d₃) / 2 then
          clebschGordanTerm d₁ d₂ d₃ i₁ i₂ (d₁ - i₁ - k) else 0) := by
  obtain ⟨_, _, _, r, hr⟩ := isTriad_iff.1 h
  -- First the Pochhammer symbols as falling factorials.
  have hshift (x : ℕ) :
      (x : ℝ) - ((d₁ - i₁ : ℕ) : ℝ) + 1 + k = x - ((d₁ - i₁ - k : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hk]
    ring
  rw [ascPochhammer_eval_neg_eq_descPochhammer, ascPochhammer_eval_neg_eq_descPochhammer,
    hshift, hshift, ← descPochhammer_eval_eq_ascPochhammer,
    ← descPochhammer_eval_eq_ascPochhammer]
  simp only [descPochhammer_eval_eq_descFactorial]
  rw [show (-1 : ℝ) ^ k * ((d₁ - i₁).choose k : ℝ) * ((-1) ^ k * (i₃.descFactorial k : ℝ)) *
      ((-1) ^ k * (((d₁ + d₃ - d₂) / 2).descFactorial k : ℝ)) *
      (((d₁ + d₂ - d₃) / 2).descFactorial (d₁ - i₁ - k) : ℝ) *
        (i₂.descFactorial (d₁ - i₁ - k) : ℝ) =
      (-1) ^ k * ((d₁ - i₁).choose k : ℝ) * ((i₃.descFactorial k *
        ((d₁ + d₃ - d₂) / 2).descFactorial k * i₂.descFactorial (d₁ - i₁ - k) *
        ((d₁ + d₂ - d₃) / 2).descFactorial (d₁ - i₁ - k) : ℕ) : ℝ) by
    push_cast
    linear_combination ((-1) ^ k * ((d₁ - i₁).choose k : ℝ) * (i₃.descFactorial k *
      ((d₁ + d₃ - d₂) / 2).descFactorial k * i₂.descFactorial (d₁ - i₁ - k) *
      ((d₁ + d₂ - d₃) / 2).descFactorial (d₁ - i₁ - k) : ℝ)) *
      neg_one_pow_mul_neg_one_pow (α := ℝ) k]
  by_cases hc : k ≤ (d₁ + d₃ - d₂) / 2 ∧ k ≤ i₃ ∧ d₁ - i₁ - k ≤ i₂ ∧
      d₁ - i₁ - k ≤ (d₁ + d₂ - d₃) / 2
  · obtain ⟨hk₂, hk₃, hs₂, hs₁⟩ := hc
    rw [ite_eq_left hs₁, clebschGordanTerm_eq (a := (d₁ + d₂ - d₃) / 2 - (d₁ - i₁ - k)) (b := k)
      (c := i₂ - (d₁ - i₁ - k)) (e := (d₁ + d₃ - d₂) / 2 - k) (f := i₃ - k) rfl (by omega) rfl
      (by omega) (by omega) (by omega)]
    -- Each falling factorial is a ratio of factorials.
    have e (n m : ℕ) (hmn : m ≤ n) : (n.descFactorial m : ℝ) = n.factorial / (n - m).factorial := by
      rw [eq_div_iff (by positivity), mul_comm]
      exact_mod_cast Nat.factorial_mul_descFactorial hmn
    have hsign : (-1 : ℝ) ^ (d₁ - i₁) = (-1) ^ k * (-1) ^ (d₁ - i₁ - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hk]
    push_cast
    rw [e _ _ hk₃, e _ _ hk₂, e _ _ hs₂, e _ _ hs₁, Nat.cast_choose ℝ hk, hsign]
    have hs : ((-1 : ℝ) ^ (d₁ - i₁ - k)) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
    field_simp
    exact hs.symm
  · -- Off the support of Racah's summand one of the falling factorials vanishes.
    have h0 : i₃.descFactorial k * ((d₁ + d₃ - d₂) / 2).descFactorial k *
        i₂.descFactorial (d₁ - i₁ - k) * ((d₁ + d₂ - d₃) / 2).descFactorial (d₁ - i₁ - k) = 0 := by
      simp only [mul_eq_zero, Nat.descFactorial_eq_zero_iff_lt]
      omega
    rw [h0, Nat.cast_zero, mul_zero]
    split_ifs with hs₁
    · rw [clebschGordanTerm_eq_zero (by omega), mul_zero]
    · rw [mul_zero]

/-- Racah's sum for the 3-j symbol may be cut off at `α = j₁ - m₁` instead of `A₁ = j₁ + j₂ - j₃`,
and reflected by `s = α - k`: the summands beyond either bound vanish. -/
private theorem sum_range_clebschGordanTerm_eq_sum_reflect (d₁ d₂ d₃ i₁ i₂ : ℕ) :
    ∑ s ∈ range ((d₁ + d₂ - d₃) / 2 + 1), clebschGordanTerm d₁ d₂ d₃ i₁ i₂ s =
      ∑ k ∈ range (d₁ - i₁ + 1), if d₁ - i₁ - k ≤ (d₁ + d₂ - d₃) / 2 then
        clebschGordanTerm d₁ d₂ d₃ i₁ i₂ (d₁ - i₁ - k) else 0 := by
  have h' : ∑ s ∈ range ((d₁ + d₂ - d₃) / 2 + 1), clebschGordanTerm d₁ d₂ d₃ i₁ i₂ s =
      ∑ s ∈ range (d₁ - i₁ + 1), if s ≤ (d₁ + d₂ - d₃) / 2 then
        clebschGordanTerm d₁ d₂ d₃ i₁ i₂ s else 0 := by
    rw [← sum_filter]
    refine (sum_subset (fun s hs ↦ ?_) fun s hs hs' ↦ ?_).symm
    · simp only [mem_filter, mem_range] at hs ⊢
      omega
    · simp only [mem_filter, mem_range, not_and, not_le] at hs hs'
      exact clebschGordanTerm_eq_zero (by omega)
  rw [h', ← sum_range_reflect]
  simp only [Nat.add_sub_cancel]

/-- **Racah's sum as a cleared terminating `₃F₂(1)`**: `(-1)^α α! γ! A₂! β! A₁!` times Racah's sum
for the 3-j symbol is `(A₁ + γ)^{(α)} (A₃ + α)^{(α)}` times the terminating sum with upper
parameters `-α, -γ, -(J + 1)` and lower parameters `-(A₁ + γ), -(A₃ + α)`, where
`α = j₁ - m₁`, `β = j₂ + m₂`, `γ = j₃ + m₃`, `A₁ = j₁ + j₂ - j₃`, `A₂ = j₁ - j₂ + j₃`,
`A₃ = -j₁ + j₂ + j₃` and `J = j₁ + j₂ + j₃`. -/
private theorem mul_sum_clebschGordanTerm_eq {d₁ d₂ d₃ i₁ i₂ i₃ : ℕ} (h : IsTriad d₁ d₂ d₃)
    (h₁ : i₁ ≤ d₁) (h₂ : i₂ ≤ d₂) (hm : 2 * (i₁ + i₂ + i₃) = d₁ + d₂ + d₃) :
    (-1) ^ (d₁ - i₁) * (((d₁ - i₁).factorial * i₃.factorial * ((d₁ + d₃ - d₂) / 2).factorial *
        i₂.factorial * ((d₁ + d₂ - d₃) / 2).factorial : ℕ) : ℝ) *
      ∑ s ∈ range ((d₁ + d₂ - d₃) / 2 + 1), clebschGordanTerm d₁ d₂ d₃ i₁ i₂ s =
    ((((d₁ + d₂ - d₃) / 2 + i₃).descFactorial (d₁ - i₁) *
        ((d₂ + d₃ - d₁) / 2 + (d₁ - i₁)).descFactorial (d₁ - i₁) : ℕ) : ℝ) *
      List.terminatingSum [-((d₁ - i₁ : ℕ) : ℝ), -(i₃ : ℝ), -(((d₁ + d₂ + d₃) / 2 + 1 : ℕ) : ℝ)]
        [-(((d₁ + d₂ - d₃) / 2 + i₃ : ℕ) : ℝ), -(((d₂ + d₃ - d₁) / 2 + (d₁ - i₁) : ℕ) : ℝ)]
        (d₁ - i₁) := by
  obtain ⟨_, _, _, r, hr⟩ := isTriad_iff.1 h
  set α := d₁ - i₁
  set A₁ := (d₁ + d₂ - d₃) / 2
  set A₂ := (d₁ + d₃ - d₂) / 2
  have hS := sum_neg_one_pow_mul_choose_ascPochhammer_sheppard α (-(i₃ : ℝ)) (-(A₂ : ℝ))
    ((A₁ : ℝ) - α + 1) ((i₂ : ℝ) - α + 1)
  have hb₁ : (ascPochhammer ℝ α).eval (-((A₁ + i₃ : ℕ) : ℝ)) ≠ 0 :=
    ascPochhammer_eval_neg_natCast_ne_zero (by omega)
  have hb₂ : (ascPochhammer ℝ α).eval (-(((d₂ + d₃ - d₁) / 2 + α : ℕ) : ℝ)) ≠ 0 :=
    ascPochhammer_eval_neg_natCast_ne_zero (by omega)
  have hF := List.terminatingSum_neg_natCast_cons_mul_prod α
    [-(i₃ : ℝ), -(((d₁ + d₂ + d₃) / 2 + 1 : ℕ) : ℝ)]
    [-((A₁ + i₃ : ℕ) : ℝ), -(((d₂ + d₃ - d₁) / 2 + α : ℕ) : ℝ)]
    (by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        exact mul_ne_zero hb₁ hb₂)
  -- The parameters of the transformed series.
  have hJ : (d₁ + d₂ + d₃) / 2 = A₁ + A₂ + (d₂ + d₃ - d₁) / 2 := by omega
  have hA₃ : (d₂ + d₃ - d₁) / 2 + α = i₂ + i₃ := by omega
  have p₁ : -(i₃ : ℝ) + -(A₂ : ℝ) - (α : ℝ) - ((A₁ : ℝ) - α + 1) - ((i₂ : ℝ) - α + 1) + 1 =
      -(((d₁ + d₂ + d₃) / 2 + 1 : ℕ) : ℝ) := by
    have hA₃' : (((d₂ + d₃ - d₁) / 2 : ℕ) : ℝ) + α = i₂ + i₃ := by exact_mod_cast hA₃
    rw [hJ]
    push_cast
    linarith
  have p₂ : -(i₃ : ℝ) - α - ((A₁ : ℝ) - α + 1) + 1 = -((A₁ + i₃ : ℕ) : ℝ) := by
    push_cast
    ring
  have p₃ : -(i₃ : ℝ) - α - ((i₂ : ℝ) - α + 1) + 1 = -(((d₂ + d₃ - d₁) / 2 + α : ℕ) : ℝ) := by
    rw [hA₃]
    push_cast
    ring
  rw [p₁, p₂, p₃] at hS
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hF
  -- The product of the lower Pochhammer symbols is the product of falling factorials.
  have hQ : (ascPochhammer ℝ α).eval (-((A₁ + i₃ : ℕ) : ℝ)) *
      (ascPochhammer ℝ α).eval (-(((d₂ + d₃ - d₁) / 2 + α : ℕ) : ℝ)) =
      (((A₁ + i₃).descFactorial α * ((d₂ + d₃ - d₁) / 2 + α).descFactorial α : ℕ) : ℝ) := by
    simp only [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]
    push_cast
    linear_combination (((A₁ + i₃).descFactorial α : ℝ) *
      ((d₂ + d₃ - d₁) / 2 + α).descFactorial α) * neg_one_pow_mul_neg_one_pow (α := ℝ) α
  rw [← hQ, sum_range_clebschGordanTerm_eq_sum_reflect, mul_sum,
    mul_comm (_ * _) (List.terminatingSum _ _ _), hF]
  refine Eq.trans (sum_congr rfl fun k hk ↦ ?_) (hS.trans (sum_congr rfl fun _ _ ↦ by ring))
  have hk' : k ≤ α := Nat.lt_succ_iff.1 (mem_range.1 hk)
  rw [neg_one_pow_mul_choose_mul_ascPochhammer h h₁ h₂ hm hk']

/-- The square root of the six factorials of Racah's formula for the 3-j symbol splits off the
four factorials `(j₁ - m₁)! (j₂ + m₂)! (j₂ - m₂)! (j₃ + m₃)!`. -/
private theorem sqrt_factorial_mul_six (d₁ d₂ d₃ i₁ i₂ i₃ : ℕ) :
    Real.sqrt ((i₁.factorial * (d₁ - i₁).factorial * i₂.factorial *
        (d₂ - i₂).factorial * i₃.factorial * (d₃ - i₃).factorial : ℕ) : ℝ) =
      ((d₁ - i₁).factorial * i₂.factorial * (d₂ - i₂).factorial * i₃.factorial : ℕ) *
        Real.sqrt (((i₁.factorial * (d₃ - i₃).factorial : ℕ) : ℝ) /
          (((d₁ - i₁).factorial * i₂.factorial * (d₂ - i₂).factorial * i₃.factorial : ℕ) : ℝ)) := by
  have hY : (0 : ℝ) < ((d₁ - i₁).factorial * i₂.factorial * (d₂ - i₂).factorial *
      i₃.factorial : ℕ) := by positivity
  have hX : ((i₁.factorial * (d₁ - i₁).factorial * i₂.factorial * (d₂ - i₂).factorial *
      i₃.factorial * (d₃ - i₃).factorial : ℕ) : ℝ) =
      ((d₁ - i₁).factorial * i₂.factorial * (d₂ - i₂).factorial * i₃.factorial : ℕ) ^ 2 *
        (((i₁.factorial * (d₃ - i₃).factorial : ℕ) : ℝ) /
          (((d₁ - i₁).factorial * i₂.factorial * (d₂ - i₂).factorial * i₃.factorial : ℕ) :
            ℝ)) := by
    field_simp [hY.ne']
    push_cast
    ring
  rw [hX, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hY.le]

/-- **The 3-j symbol as a terminating `₃F₂(1)`** (DLMF 34.2.6): for an admissible triple,
indices `i₁ ≤ d₁`, `i₂ ≤ d₂` and `m₁ + m₂ + m₃ = 0`, the 3-j symbol `(j₁ j₂ j₃; m₁ m₂ m₃)` is
`(-1)^{j₂ - m₁ + m₃} (j₁ + j₂ + m₃)! (j₂ + j₃ - m₁)! / (Δ(j₁ j₂ j₃) (j₁ + j₂ + j₃ + 1)!)` times
`√((j₁ + m₁)! (j₃ - m₃)! / ((j₁ - m₁)! (j₂ + m₂)! (j₂ - m₂)! (j₃ + m₃)!))` times the terminating
sum with upper parameters `-j₁ + m₁`, `-j₃ - m₃`, `-j₁ - j₂ - j₃ - 1` and lower parameters
`-j₁ - j₂ - m₃`, `-j₂ - j₃ + m₁`, cut off at `j₁ - m₁`. The lower parameters are nonpositive
integers at most `-(j₁ - m₁)`, so no retained term has a zero denominator. The exponent of the sign
is written `j₁ + j₂ - j₃ + i₁ + i₃`, which has the parity of `j₂ - m₁ + m₃`. For `i₃ > d₃` both
sides are `0`. -/
theorem threeJ_eq_terminatingSum {d₁ d₂ d₃ i₁ i₂ i₃ : ℕ} (h : IsTriad d₁ d₂ d₃) (h₁ : i₁ ≤ d₁)
    (h₂ : i₂ ≤ d₂) (hm : 2 * (i₁ + i₂ + i₃) = d₁ + d₂ + d₃) :
    threeJ d₁ d₂ d₃ i₁ i₂ i₃ =
      (-1) ^ ((d₁ + d₂ - d₃) / 2 + i₁ + i₃) *
          ((((d₁ + d₂ - d₃) / 2 + i₃).factorial *
            ((d₂ + d₃ - d₁) / 2 + (d₁ - i₁)).factorial : ℕ) : ℝ) /
          (triangleCoefficient d₁ d₂ d₃ * (((d₁ + d₂ + d₃) / 2 + 1).factorial : ℕ)) *
        Real.sqrt (((i₁.factorial * (d₃ - i₃).factorial : ℕ) : ℝ) /
          (((d₁ - i₁).factorial * i₂.factorial * (d₂ - i₂).factorial * i₃.factorial : ℕ) : ℝ)) *
        List.terminatingSum
          [-((d₁ - i₁ : ℕ) : ℝ), -(i₃ : ℝ), -(((d₁ + d₂ + d₃) / 2 + 1 : ℕ) : ℝ)]
          [-(((d₁ + d₂ - d₃) / 2 + i₃ : ℕ) : ℝ), -(((d₂ + d₃ - d₁) / 2 + (d₁ - i₁) : ℕ) : ℝ)]
          (d₁ - i₁) := by
  obtain ⟨_, _, _, r, hr⟩ := isTriad_iff.1 h
  have hcore := mul_sum_clebschGordanTerm_eq h h₁ h₂ hm
  set F := List.terminatingSum
    [-((d₁ - i₁ : ℕ) : ℝ), -(i₃ : ℝ), -(((d₁ + d₂ + d₃) / 2 + 1 : ℕ) : ℝ)]
    [-(((d₁ + d₂ - d₃) / 2 + i₃ : ℕ) : ℝ), -(((d₂ + d₃ - d₁) / 2 + (d₁ - i₁) : ℕ) : ℝ)] (d₁ - i₁)
  set Δ := triangleCoefficient d₁ d₂ d₃ with hΔ
  have hΔ0 : Δ ≠ 0 := (triangleCoefficient_pos _ _ _).ne'
  have hΔsq := sq_triangleCoefficient d₁ d₂ d₃
  rw [← hΔ] at hΔsq
  -- Each falling factorial is a ratio of factorials.
  have e (n m : ℕ) (hmn : m ≤ n) : (n.descFactorial m : ℝ) = n.factorial / (n - m).factorial := by
    rw [eq_div_iff (by positivity), mul_comm]
    exact_mod_cast Nat.factorial_mul_descFactorial hmn
  push_cast at hcore
  rw [e _ _ (by omega), e _ _ (by omega),
    show (d₁ + d₂ - d₃) / 2 + i₃ - (d₁ - i₁) = d₂ - i₂ by omega,
    show (d₂ + d₃ - d₁) / 2 + (d₁ - i₁) - (d₁ - i₁) = (d₂ + d₃ - d₁) / 2 by omega] at hcore
  by_cases h₃ : i₃ ≤ d₃
  swap
  · -- For `i₃ > d₃` Racah's sum vanishes, hence so does the terminating sum.
    rw [sum_eq_zero fun s _ ↦ clebschGordanTerm_eq_zero (by omega), mul_zero, eq_comm] at hcore
    have hF : F = 0 := by
      simpa only [mul_eq_zero, div_eq_zero_iff, Nat.cast_eq_zero, Nat.factorial_ne_zero,
        or_self, false_or] using hcore
    rw [threeJ_eq_zero_of_notMem_support fun h' ↦ h₃ h'.2.2.2.1, hF, mul_zero]
  have hsign : (-1 : ℝ) ^ ((d₁ + d₃ - d₂) / 2 + 2 * d₃ - i₃) =
      (-1) ^ ((d₁ + d₂ - d₃) / 2 + i₁ + i₃) * (-1) ^ (d₁ - i₁) := by
    rw [← pow_add]
    exact neg_one_pow_congr (by rw [Nat.even_iff, Nat.even_iff]; omega)
  rw [threeJ_eq_racahSum h h₁ h₂ hm, sqrt_factorial_mul_six, hsign]
  -- Solve for Racah's sum; then only `Δ² (J + 1)! = A₁! A₂! A₃!` is left.
  have hP : (-1 : ℝ) ^ (d₁ - i₁) * ((d₁ - i₁).factorial * i₃.factorial *
      ((d₁ + d₃ - d₂) / 2).factorial * i₂.factorial * ((d₁ + d₂ - d₃) / 2).factorial) ≠ 0 := by
    positivity
  replace hcore := eq_div_of_mul_eq hP ((mul_comm _ _).trans hcore)
  rw [eq_div_iff (by positivity)] at hΔsq
  push_cast at hΔsq
  rw [hcore, ← hΔ]
  push_cast
  field_simp
  linear_combination F * hΔsq

/-- The triangle coefficient `Δ(1 j j) = 1 / √(2j (2j + 1) (2j + 2))` for `j = (e + 1) / 2`. -/
private theorem triangleCoefficient_two_succ_succ (e : ℕ) :
    triangleCoefficient 2 (e + 1) (e + 1) =
      (Real.sqrt (((e + 1) * (e + 1 + 1) * (e + 1 + 2) : ℕ) : ℝ))⁻¹ := by
  rw [triangleCoefficient_eq_sqrt (p := 1) (q := 1) (r := e) (n := e + 2) (by omega) (by omega)
    (by omega) (by omega), ← Real.sqrt_inv]
  congr 1
  simp only [Nat.factorial_succ, Nat.factorial_zero]
  push_cast
  field_simp
  ring

/-- **Spin one, `m₃ = 0`** (DLMF 34.3.2): for `|m| ≤ j`,
`(j j 1; m -m 0) = (-1)^{j - m} 2m / √(2j (2j + 1) (2j + 2))`. For `j = 0` both sides are `0`,
the right side through the junk value of division by `0`. -/
theorem threeJ_spin_one_zero {d i : ℕ} (h : i ≤ d) :
    threeJ d d 2 i (d - i) 1 =
      (-1) ^ (d - i) * (2 * (i : ℝ) - d) / Real.sqrt ((d * (d + 1) * (d + 2) : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain rfl : i = 0 := by omega
    rw [threeJ_eq_zero_of_notMem_support fun h' ↦ by have := isTriad_iff.1 h'.1; omega]
    simp
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, e + 1 - i = c := ⟨_, rfl⟩
  rw [hc, threeJ_cycle, threeJ_cycle, threeJ_eq_terminatingSum
    (isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨e + 2, by omega⟩⟩) (by omega) h (by omega),
    triangleCoefficient_two_succ_succ, show (2 + (e + 1) - (e + 1)) / 2 = 1 by omega,
    show (e + 1 + (e + 1) - 2) / 2 = e by omega,
    show (2 + (e + 1) + (e + 1)) / 2 = e + 2 by omega, show e + 1 - c = i by omega]
  simp only [Nat.reduceSub, zero_add, hc, List.terminatingSum_succ, List.terminatingSum_zero,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, ascPochhammer_one,
    Polynomial.eval_X]
  have hci : (c : ℝ) + i = e + 1 := by exact_mod_cast (by omega : c + i = e + 1)
  have hX : (0 : ℝ) < (((e + 1) * (e + 1 + 1) * (e + 1 + 2) : ℕ) : ℝ) := by positivity
  have hR : Real.sqrt (((Nat.factorial 1 * i.factorial : ℕ) : ℝ) /
      ((Nat.factorial 1 * i.factorial * c.factorial * c.factorial : ℕ) : ℝ)) =
        (c.factorial : ℝ)⁻¹ := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (c.factorial : ℝ)⁻¹)]
    congr 1
    push_cast
    field_simp
  rw [hR, show 1 + 1 + c = c + 2 * 1 by ring, pow_add, pow_mul, neg_one_sq, one_pow, mul_one,
    add_comm 1 c]
  simp only [Nat.factorial_succ]
  push_cast
  have hs := (Real.sqrt_pos.2 hX).ne'
  push_cast at hs
  field_simp
  rw [Real.sq_sqrt (by positivity), Nat.factorial_zero, Nat.cast_one]
  linear_combination (-2 * ((e + 1) * (e + 1 + 1) * (e + 2 + 1) : ℝ)) * hci

/-- **Spin one, `m₃ = 1`** (DLMF 34.3.3): for `-j ≤ m ≤ j - 1`,
`(j j 1; m -m-1 1) = (-1)^{j - m} √(2 (j - m) (j + m + 1) / (2j (2j + 1) (2j + 2)))`. For `m = j`,
and for an index `i > d` out of range, both sides are `0`. -/
theorem threeJ_spin_one_one (d i : ℕ) :
    threeJ d d 2 i (d - i - 1) 2 = (-1) ^ (d - i) *
      Real.sqrt (((2 * (d - i) * (i + 1) : ℕ) : ℝ) / ((d * (d + 1) * (d + 2) : ℕ) : ℝ)) := by
  rcases le_or_gt d i with hi | hi
  · rw [threeJ_eq_zero_of_notMem_support fun h' ↦ by omega, Nat.sub_eq_zero_of_le hi]
    simp
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, e + 1 - i - 1 = c := ⟨_, rfl⟩
  rw [hc, threeJ_cycle, threeJ_cycle, threeJ_eq_terminatingSum
    (isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨e + 2, by omega⟩⟩) le_rfl hi.le (by omega),
    triangleCoefficient_two_succ_succ, show (2 + (e + 1) - (e + 1)) / 2 = 1 by omega,
    show (e + 1 + (e + 1) - 2) / 2 = e by omega, show (2 + (e + 1) + (e + 1)) / 2 = e + 2 by omega,
    show e + 1 - c = i + 1 by omega, show e + 1 - i = c + 1 by omega, Nat.sub_self,
    List.terminatingSum_zero, mul_one, show 1 + c = c + 1 by ring, show e + 0 = e by ring,
    show 1 + 2 + c = c + 1 + 2 * 1 by ring, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  set X : ℝ := (((e + 1) * (e + 1 + 1) * (e + 1 + 2) : ℕ) : ℝ) with hX
  have hX0 : 0 < X := by positivity
  -- The right side is `√X (c + 1)! e! / (e + 3)!` times the square root on the left.
  have hT : (((2 * (c + 1) * (i + 1) : ℕ) : ℝ) / X) =
      (Real.sqrt X * ((c + 1).factorial * e.factorial : ℕ) / ((e + 2 + 1).factorial : ℕ)) ^ 2 *
        (((Nat.factorial 2 * (i + 1).factorial : ℕ) : ℝ) /
          ((Nat.factorial 0 * i.factorial * (c + 1).factorial * c.factorial : ℕ) : ℝ)) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hX0.le, hX]
    simp only [Nat.factorial_succ, Nat.factorial_zero]
    push_cast
    field_simp
    ring
  rw [mul_div_assoc, mul_assoc, hT, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  field_simp

end TauCeti.SU2
