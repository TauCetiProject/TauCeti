/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Weights of lowest `K`-types relative to the vacuum

Let `n` rows `I` carry signs `ε` and `n'` columns `I'` carry signs `ε'`. On the Fock module of
the dual pair (`TauCeti/Algebra/Lie/GeneralLinear/Oscillator/DualPair.lean`) the vacuum has the
weight `(#{c | ε r = ε' c} - #{c | ε r ≠ ε' c}) / 2` at the row `r`. The weight
`Λ(l) r - γ + n' / 2` of the lowest `K`-type `Λ` (`TauCeti.lowestKType`) of a doubled parameter
`l`, minus this vacuum weight, is the integer
`TauCeti.fockRelWeight ε ε' γ l r = Λ(l) r - γ + #{c | ε r ≠ ε' c}`.

For a parameter `m` of the columns matching `l` (`TauCeti.DiscreteSeries.IsMatching` with the
columns as first space), matched rows and columns have equal relative weights. This weight count
is a first step towards the uniqueness of joint harmonics
(`TauCeti/RepresentationTheory/DiscreteSeries/JointHarmonic.lean`).

The signs are units of `ℤ`, as in `TauCeti.DiscreteSeries.IsMatching`, while the Fock module
records them as Booleans. The vacuum weight above is meant for the signs `true ↦ 1`,
`false ↦ -1`; it and `fockRelWeight` involve the signs only through the conditions `ε i = ε j`
and `ε r = ε' c` (see `TauCeti.lowestKType_def`), which this relabelling preserves.

## Main definitions

* `TauCeti.fockRelWeight`: the weight of the lowest `K`-type at a row relative to the vacuum.

## Main results

* `TauCeti.two_mul_fockRelWeight`, `TauCeti.DiscreteSeries.HasGap.two_mul_fockRelWeight`: twice
  the relative weight as the shifted entry plus sums of signs.
* `TauCeti.intUnits_mul_eq_ite`, `TauCeti.intUnits_mul_sign_add_eq_of_pos`,
  `TauCeti.intUnits_mul_sign_add_eq_zero_of_abs_lt`: identities between products of signs.
* `TauCeti.DiscreteSeries.IsMatching.fockRelWeight_eq`: matched rows and columns have equal
  relative weights.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/DiscreteSeries/Theta/FockJointHarmonics.lean`, declarations
`New.HCParam.HasGap.two_mul_relWeight`, `New.IsMatch.sum_cols_le_sum_rows` and
`New.IsMatch.relWeight_eq_neg`. There the column action is the contragredient of the one here, so
matched relative weights are opposite.

Also adapted from the second half of the closed Tau Ceti pull request
[#56122](https://github.com/TauCetiProject/TauCeti/pull/56122) by tauceti-ai-for-science:
`fockRelWeight`, `two_mul_fockRelWeight`, `IsMatching.fockRelWeight_eq` and its summand lemmas,
here `intUnits_mul_sign_add_eq_of_pos` and `intUnits_mul_sign_add_eq_zero_of_abs_lt`.
-/

public section

namespace TauCeti

open Finset Fintype DiscreteSeries

variable {I I' : Type*} [Fintype I] [Fintype I']

/-- The weight `Λ(l) r - γ + n' / 2` at the row `r` of the lowest `K`-type of `l`, minus the
weight `(#{c | ε r = ε' c} - #{c | ε r ≠ ε' c}) / 2` of the vacuum there, where `n'` is the
number of columns: the integer `Λ(l) r - γ + #{c | ε r ≠ ε' c}`. -/
def fockRelWeight (ε : I → ℤˣ) (ε' : I' → ℤˣ) (γ : ℤ) (l : I → ℤ) (r : I) : ℤ :=
  lowestKType ε l r - γ + #{c | ε r ≠ ε' c}

/-- Definitional unfolding of `TauCeti.fockRelWeight`. -/
theorem fockRelWeight_def (ε : I → ℤˣ) (ε' : I' → ℤˣ) (γ : ℤ) (l : I → ℤ) (r : I) :
    fockRelWeight ε ε' γ l r = lowestKType ε l r - γ + #{c | ε r ≠ ε' c} :=
  (rfl)

/-- The product of two signs `e e' : ℤˣ`, read in `ℤ`, is `1` when they agree and `-1`
otherwise. -/
theorem intUnits_mul_eq_ite (e e' : ℤˣ) : (e : ℤ) * e' = if e = e' then 1 else -1 := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> rcases Int.units_eq_one_or e' with rfl | rfl <;>
    decide

variable {gap : ℕ} {ε : I → ℤˣ} {ε' : I' → ℤˣ} {γ γ' : ℤ} {l : I → ℤ} {m : I' → ℤ}

/-- **Twice the relative weight** is the shifted entry `l r - 2γ + n'` plus
`∑ j, ε r ε j sign (l j - l r) - ∑ c, ε r ε' c`, when `l` is injective and
`l r + card I - 1` is even. -/
theorem two_mul_fockRelWeight (hl : Function.Injective l) (r : I)
    (hpar : Even (l r + card I - 1)) :
    2 * fockRelWeight ε ε' γ l r = shiftedEntry γ (card I') l r +
      ∑ j, (ε r : ℤ) * ε j * (l j - l r).sign - ∑ c, (ε r : ℤ) * ε' c := by
  have h_rows : twoRhoOn l (fun a b ↦ ε a ≠ ε b) r - twoRhoOn l (fun a b ↦ ε a = ε b) r =
      ∑ j, (ε r : ℤ) * ε j * (l j - l r).sign := by
    push_cast [twoRhoOn_def, card_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [intUnits_mul_eq_ite]
    rcases lt_trichotomy (l j) (l r) with h | h | h <;> by_cases he : ε r = ε j <;>
      simp [he, h, h.not_gt, Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos]
  have h_cols : (2 * #{c | ε r ≠ ε' c} : ℤ) = card I' - ∑ c, (ε r : ℤ) * ε' c := by
    push_cast [Fintype.card_eq_sum_ones, card_filter, ← sum_sub_distrib, mul_sum,
      intUnits_mul_eq_ite]
    refine sum_congr rfl fun c _ ↦ ?_
    by_cases he : ε r = ε' c <;> simp [he]
  rw [fockRelWeight_def, mul_add, mul_sub, two_mul_lowestKType ε hl r hpar, shiftedEntry_def,
    ← h_rows, twoRhoOn_top_eq_add l ε r]
  linarith

/-- **Twice the relative weight** of a `HasGap` parameter, as in
`TauCeti.two_mul_fockRelWeight`. -/
theorem DiscreteSeries.HasGap.two_mul_fockRelWeight (hg : HasGap gap ε l) (r : I) :
    2 * fockRelWeight ε ε' γ l r = shiftedEntry γ (card I') l r +
      ∑ j, (ε r : ℤ) * ε j * (l j - l r).sign - ∑ c, (ε r : ℤ) * ε' c :=
  TauCeti.two_mul_fockRelWeight hg.injective r (hg.parity r)

/-! ### Termwise comparisons -/

/-- Let `e₁ e₂ e₃ e₄` be signs and `a b` integers such that `e₁ e₃ a` and `e₂ e₄ b` are positive.
Then `e₃ e₄ sign (b - a) + e₁ e₄ = e₁ e₂ sign (b - a) + e₃ e₂`. These are the summands of
`TauCeti.DiscreteSeries.IsMatching.fockRelWeight_eq` at matched pairs `(r, c)`, `(j, d)` with
signs `e₁`, `e₃`, resp. `e₂`, `e₄`, and common shifted entries `a`, resp. `b`. -/
theorem intUnits_mul_sign_add_eq_of_pos (e₁ e₂ e₃ e₄ : ℤˣ) {a b : ℤ}
    (ha : 0 < (e₁ * e₃ : ℤˣ) * a)
    (hb : 0 < (e₂ * e₄ : ℤˣ) * b) :
    (e₃ : ℤ) * e₄ * (b - a).sign + e₁ * e₄ = e₁ * e₂ * (b - a).sign + e₃ * e₂ := by
  rcases lt_trichotomy (b - a) 0 with h | h | h <;>
    simp only [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h, Int.sign_zero] <;>
    obtain rfl | rfl := Int.units_eq_one_or e₁ <;> obtain rfl | rfl := Int.units_eq_one_or e₂ <;>
    obtain rfl | rfl := Int.units_eq_one_or e₃ <;> obtain rfl | rfl := Int.units_eq_one_or e₄ <;>
    simp at ha hb ⊢ <;> omega

/-- Let `e₁ e₂ e₃` be signs and `a b` integers with `|b| < e₁ e₃ a`. Then
`e₁ e₂ sign (b - a) + e₃ e₂ = 0`. This is the summand of
`TauCeti.DiscreteSeries.IsMatching.fockRelWeight_eq` at a central index of sign `e₂` and shifted
entry `b`. -/
theorem intUnits_mul_sign_add_eq_zero_of_abs_lt (e₁ e₂ e₃ : ℤˣ) {a b : ℤ}
    (hb : |b| < (e₁ * e₃ : ℤˣ) * a) : (e₁ : ℤ) * e₂ * (b - a).sign + e₃ * e₂ = 0 := by
  rw [abs_lt] at hb
  rcases lt_trichotomy (b - a) 0 with h | h | h <;>
    simp only [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h, Int.sign_zero] <;>
    obtain rfl | rfl := Int.units_eq_one_or e₁ <;> obtain rfl | rfl := Int.units_eq_one_or e₂ <;>
    obtain rfl | rfl := Int.units_eq_one_or e₃ <;> simp at hb ⊢ <;> omega

namespace DiscreteSeries.IsMatching

variable (hm : IsMatching gap ε' ε γ γ' m l)
include hm

/-- **Matched relative weights agree.** For a parameter `m` of the columns matching `l`, the
relative weights of a matched row `r` and column `c` are equal. -/
theorem fockRelWeight_eq {c : I'} {r : I} (hrc : IsMatchedPair ε' ε γ γ' m l c r) :
    fockRelWeight ε ε' γ l r = fockRelWeight ε' ε γ' m c := by
  -- By `two_mul_fockRelWeight` this is an equality of a sum over the rows and a sum over the
  -- columns, which agree termwise along the matching and vanish at central indices.
  obtain ⟨h_eq, h_lt⟩ := isMatchedPair_iff.1 hrc
  have hL i j := (shiftedEntry_sub_shiftedEntry γ (card I') l i j).symm
  have hM i j := (shiftedEntry_sub_shiftedEntry γ' (card I) m i j).symm
  let F (j : I) : ℤ := (ε r : ℤ) * ε j * (l j - l r).sign + ε' c * ε j
  let G (d : I') : ℤ := (ε' c : ℤ) * ε' d * (m d - m c).sign + ε r * ε' d
  have h_matched (d : I') (j : I) (h : IsMatchedPair ε' ε γ γ' m l d j) : G d = F j := by
    simp only [F, G, hL, hM, ← h_eq, ← (isMatchedPair_iff.1 h).1]
    exact intUnits_mul_sign_add_eq_of_pos _ _ _ _ ((abs_nonneg _).trans_lt h_lt)
      ((abs_nonneg _).trans_lt (isMatchedPair_iff.1 h).2)
  have h_row (j : I) (hj : |shiftedEntry γ (card I') l j| < (card I : ℤ) - card I') : F j = 0 := by
    simp only [F, hL]
    exact intUnits_mul_sign_add_eq_zero_of_abs_lt _ _ _ (hj.trans ((le_abs_self _).trans_lt h_lt))
  have h_col (d : I') (hd : |shiftedEntry γ' (card I) m d| < (card I' : ℤ) - card I) :
      G d = 0 := by
    simp only [G, hM]
    exact intUnits_mul_sign_add_eq_zero_of_abs_lt _ _ _
      (hd.trans ((le_abs_self _).trans_lt (isMatchedPair_iff.1 hrc.symm).2))
  have h_ge := hm.sum_le_sum (-F) (-G) (fun d j h ↦ neg_le_neg (h_matched d j h).ge)
    (fun j hj ↦ neg_nonneg.2 (h_row j hj).le) fun d hd ↦ neg_nonpos.2 (h_col d hd).ge
  simp only [Pi.neg_apply, sum_neg_distrib, neg_le_neg_iff] at h_ge
  have h_sum : ∑ d, G d = ∑ j, F j := le_antisymm
    (hm.sum_le_sum F G (fun d j h ↦ (h_matched d j h).le) (fun j hj ↦ (h_row j hj).ge)
      fun d hd ↦ (h_col d hd).le) h_ge
  have h_r := hm.right.two_mul_fockRelWeight (ε' := ε') (γ := γ) r
  have h_c := hm.left.two_mul_fockRelWeight (ε' := ε) (γ := γ') c
  simp only [F, G, sum_add_distrib] at h_sum
  linarith

end DiscreteSeries.IsMatching

end TauCeti
