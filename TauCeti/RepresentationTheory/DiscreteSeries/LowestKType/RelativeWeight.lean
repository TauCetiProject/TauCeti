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
import Mathlib.Tactic.Ring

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

* `TauCeti.DiscreteSeries.HasGap.two_mul_fockRelWeight`: twice the relative weight as the shifted
  entry plus sums of signs.
* `TauCeti.DiscreteSeries.IsMatching.sum_le_sum`: comparison of a sum over the first space with a
  sum over the second along a matching.
* `TauCeti.DiscreteSeries.IsMatching.fockRelWeight_eq`: matched rows and columns have equal
  relative weights.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/DiscreteSeries/Theta/FockJointHarmonics.lean`, declarations
`New.HCParam.HasGap.two_mul_relWeight`, `New.IsMatch.sum_cols_le_sum_rows` and
`New.IsMatch.relWeight_eq_neg`. There the column action is the contragredient of the one here, so
matched relative weights are opposite.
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

/-- The product of two signs is `1` when they agree and `-1` otherwise. -/
private theorem units_mul_units (e e' : ℤˣ) : (e : ℤ) * e' = if e = e' then 1 else -1 := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> rcases Int.units_eq_one_or e' with rfl | rfl <;>
    decide

variable {gap : ℕ} {ε : I → ℤˣ} {ε' : I' → ℤˣ} {γ γ' : ℤ} {l : I → ℤ} {m : I' → ℤ}

/-- **Twice the relative weight** is the shifted entry `l r - 2γ + n'` plus
`∑ j, ε r ε j sign (l j - l r) - ∑ c, ε r ε' c`. -/
theorem DiscreteSeries.HasGap.two_mul_fockRelWeight (hg : HasGap gap ε l) (r : I) :
    2 * fockRelWeight ε ε' γ l r = shiftedEntry γ (card I') l r +
      ∑ j, (ε r : ℤ) * ε j * (l j - l r).sign - ∑ c, (ε r : ℤ) * ε' c := by
  have h_rows : twoRhoOn l (fun a b ↦ ε a ≠ ε b) r - twoRhoOn l (fun a b ↦ ε a = ε b) r =
      ∑ j, (ε r : ℤ) * ε j * (l j - l r).sign := by
    push_cast [twoRhoOn_def, card_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [units_mul_units]
    rcases lt_trichotomy (l j) (l r) with h | h | h <;> by_cases he : ε r = ε j <;>
      simp [he, h, h.not_gt, Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos]
  have h_cols : (2 * #{c | ε r ≠ ε' c} : ℤ) = card I' - ∑ c, (ε r : ℤ) * ε' c := by
    push_cast [Fintype.card_eq_sum_ones, card_filter, ← sum_sub_distrib, mul_sum, units_mul_units]
    refine sum_congr rfl fun c _ ↦ ?_
    by_cases he : ε r = ε' c <;> simp [he]
  rw [fockRelWeight, mul_add, mul_sub, hg.two_mul_lowestKType, shiftedEntry_def, ← h_rows,
    twoRhoOn_top_eq_add l ε r]
  linarith

/-! ### Termwise comparisons -/

/-- Shifting preserves differences of entries. -/
private theorem sub_eq_shiftedEntry_sub {ι : Type*} (γ : ℤ) (k : ℕ) (l : ι → ℤ) (i j : ι) :
    l i - l j = shiftedEntry γ k l i - shiftedEntry γ k l j := by
  rw [shiftedEntry_def, shiftedEntry_def]; ring

/-- Summands of `fockRelWeight_eq` at matched pairs `(r, c)`, `(j, d)` with signs `e₁`, `e₃`,
resp. `e₂`, `e₄`, and common shifted entries `a`, resp. `b`. -/
private theorem matched_summand_eq (e₁ e₂ e₃ e₄ : ℤˣ) {a b : ℤ} (ha : 0 < (e₁ * e₃ : ℤˣ) * a)
    (hb : 0 < (e₂ * e₄ : ℤˣ) * b) :
    (e₃ : ℤ) * e₄ * (b - a).sign + e₁ * e₄ = e₁ * e₂ * (b - a).sign + e₃ * e₂ := by
  rcases lt_trichotomy (b - a) 0 with h | h | h <;>
    simp only [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h, Int.sign_zero] <;>
    obtain rfl | rfl := Int.units_eq_one_or e₁ <;> obtain rfl | rfl := Int.units_eq_one_or e₂ <;>
    obtain rfl | rfl := Int.units_eq_one_or e₃ <;> obtain rfl | rfl := Int.units_eq_one_or e₄ <;>
    simp at ha hb ⊢ <;> omega

/-- Summand of `fockRelWeight_eq` at a central index of sign `e₂` and shifted entry `b`. -/
private theorem central_summand_eq_zero (e₁ e₂ e₃ : ℤˣ) {a b : ℤ}
    (hb : |b| < (e₁ * e₃ : ℤˣ) * a) : (e₁ : ℤ) * e₂ * (b - a).sign + e₃ * e₂ = 0 := by
  rw [abs_lt] at hb
  rcases lt_trichotomy (b - a) 0 with h | h | h <;>
    simp only [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h, Int.sign_zero] <;>
    obtain rfl | rfl := Int.units_eq_one_or e₁ <;> obtain rfl | rfl := Int.units_eq_one_or e₂ <;>
    obtain rfl | rfl := Int.units_eq_one_or e₃ <;> simp at hb ⊢ <;> omega

namespace DiscreteSeries.IsMatching

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {s : ι₁ → ℤˣ} {t : ι₂ → ℤˣ} {l₁ : ι₁ → ℤ}
  {l₂ : ι₂ → ℤ}

/-- **Comparison of sums along a matching.** `∑ c, G c ≤ ∑ r, F r` provided that `G c ≤ F r`
for every matched pair `(c, r)`, that `0 ≤ F r` for every central `r` and that `G c ≤ 0` for
every central `c`. -/
theorem sum_le_sum (hm : IsMatching gap s t γ γ' l₁ l₂) (F : ι₂ → ℤ) (G : ι₁ → ℤ)
    (h_matched : ∀ c r, IsMatchedPair s t γ γ' l₁ l₂ c r → G c ≤ F r)
    (h_right : ∀ r, |shiftedEntry γ (card ι₁) l₂ r| < (card ι₂ : ℤ) - card ι₁ → 0 ≤ F r)
    (h_left : ∀ c, |shiftedEntry γ' (card ι₂) l₁ c| < (card ι₁ : ℤ) - card ι₂ → G c ≤ 0) :
    ∑ c, G c ≤ ∑ r, F r := by
  classical
  -- Compare both sides with the sum of `F r` over the matched pairs `(c, r)`.
  calc ∑ c, G c ≤ ∑ c, ∑ r, if IsMatchedPair s t γ γ' l₁ l₂ c r then F r else 0 := by
        gcongr with c
        obtain ⟨r, hr⟩ | hc := hm.left_matched_or_central c
        · rw [sum_eq_single_of_mem r (mem_univ r) fun r' _ hne ↦ ite_eq_right fun h ↦
            hne (hr.right_eq_of_isMatchedPair hm.right.injective h).symm, ite_eq_left hr]
          exact h_matched c r hr
        · rw [Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun h ↦ ?_]
          · exact h_left c hc
          have := h.abs_lt
          rw [(isMatchedPair_iff.1 h).1, abs_sub_comm] at this
          exact (hc.trans_le ((le_abs_self _).trans this.le)).false
    _ = ∑ r, ∑ c, if IsMatchedPair s t γ γ' l₁ l₂ c r then F r else 0 := sum_comm
    _ ≤ ∑ r, F r := by
        gcongr with r
        obtain ⟨c, hc⟩ | hr := hm.right_matched_or_central r
        · rw [sum_eq_single_of_mem c (mem_univ c) fun c' _ hne ↦ ite_eq_right fun h ↦
            hne (h.left_eq_of_isMatchedPair hm.left.injective hc), ite_eq_left hc]
        · rw [Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun h ↦
            (hr.trans_le ((le_abs_self _).trans h.abs_lt.le)).false]
          exact h_right r hr

variable (hm : IsMatching gap ε' ε γ γ' m l)
include hm

/-- **Matched relative weights agree.** For a parameter `m` of the columns matching `l`, the
relative weights of a matched row `r` and column `c` are equal. -/
theorem fockRelWeight_eq {c : I'} {r : I} (hrc : IsMatchedPair ε' ε γ γ' m l c r) :
    fockRelWeight ε ε' γ l r = fockRelWeight ε' ε γ' m c := by
  -- By `two_mul_fockRelWeight` this is an equality of a sum over the rows and a sum over the
  -- columns, which agree termwise along the matching and vanish at central indices.
  obtain ⟨h_eq, h_lt⟩ := isMatchedPair_iff.1 hrc
  have hL := sub_eq_shiftedEntry_sub γ (card I') l
  have hM := sub_eq_shiftedEntry_sub γ' (card I) m
  let F (j : I) : ℤ := (ε r : ℤ) * ε j * (l j - l r).sign + ε' c * ε j
  let G (d : I') : ℤ := (ε' c : ℤ) * ε' d * (m d - m c).sign + ε r * ε' d
  have h_matched (d : I') (j : I) (h : IsMatchedPair ε' ε γ γ' m l d j) : G d = F j := by
    simp only [F, G, hL, hM, ← h_eq, ← (isMatchedPair_iff.1 h).1]
    exact matched_summand_eq _ _ _ _ ((abs_nonneg _).trans_lt h_lt)
      ((abs_nonneg _).trans_lt (isMatchedPair_iff.1 h).2)
  have h_row (j : I) (hj : |shiftedEntry γ (card I') l j| < (card I : ℤ) - card I') : F j = 0 := by
    simp only [F, hL]
    exact central_summand_eq_zero _ _ _ (hj.trans ((le_abs_self _).trans_lt h_lt))
  have h_col (d : I') (hd : |shiftedEntry γ' (card I) m d| < (card I' : ℤ) - card I) :
      G d = 0 := by
    simp only [G, hM]
    exact central_summand_eq_zero _ _ _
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
