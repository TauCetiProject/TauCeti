/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Basic
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Data.Int.Sign
import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Order
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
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
columns as first space), matched rows and columns have equal relative weights. When the gap is at
least `n - n'`, a row whose shifted entry `L` satisfies `n' - n < s L` for a sign `s` has relative
weight of sign `s` or zero.
These weight counts are used for the uniqueness of joint harmonics
(`TauCeti/RepresentationTheory/DiscreteSeries/JointHarmonic/Uniqueness.lean`), and they also give
the existence of joint harmonics
(`TauCeti.DiscreteSeries.IsMatching.exists_isJointHarmonic_of_gap_bounds`,
`TauCeti/RepresentationTheory/DiscreteSeries/JointHarmonic/Exists.lean`).

The signs are units of `ℤ`, as in `TauCeti.DiscreteSeries.IsMatching`, while the Fock module
records them as Booleans. The vacuum weight above is meant for the signs `true ↦ 1`,
`false ↦ -1`; it and `fockRelWeight` involve the signs only through the conditions `ε i = ε j`
and `ε r = ε' c` (see `TauCeti.lowestKType_def`), which this relabelling preserves.

## Main definitions

* `TauCeti.fockRelWeight`: the weight of the lowest `K`-type at a row relative to the vacuum.

## Main results

* `TauCeti.lowestKType_cast_eq_add_fockRelWeight`: the lowest `K`-type weight for the
  Boolean signs of the Fock module is the vacuum weight plus the relative weight.
* `TauCeti.two_mul_fockRelWeight`, `TauCeti.DiscreteSeries.HasGap.two_mul_fockRelWeight`: twice
  the relative weight as the shifted entry plus sums of signs.
* `TauCeti.fockRelWeight_le_of_sign_eq`,
  `TauCeti.DiscreteSeries.HasGap.fockRelWeight_le_of_sign_eq`: on rows of one sign, the
  relative weight is monotone in `l`.
* `TauCeti.DiscreteSeries.IsMatching.fockRelWeight_eq`: matched rows and columns have equal
  relative weights.
* `TauCeti.DiscreteSeries.IsMatching.units_mul_fockRelWeight_nonneg`: when the gap is at least
  `n - n'`, a row whose shifted entry `L` satisfies `n' - n < s L` for a sign `s` has relative
  weight of sign `s` or zero.
* `TauCeti.DiscreteSeries.IsMatching.exists_isMatchedPair_of_fockRelWeight_ne_zero`: a row of
  nonzero relative weight is matched, and the sign of its relative weight is the product of the
  signs of the row and of its matched column.
* `TauCeti.DiscreteSeries.IsMatching.exists_isMatchedPair_of_outer`: let `r` be matched with `c`.
  A row of the sign of `r` further out in the order of `l`, in the direction of the product of the
  signs of `r` and `c`, is matched with a column of the sign of `c`, and its relative weight is at
  least as large in absolute value.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/DiscreteSeries/Theta/FockJointHarmonics.lean`, declarations
`New.HCParam.HasGap.two_mul_relWeight`, `New.IsMatch.sum_cols_le_sum_rows`,
`New.IsMatch.relWeight_eq_neg` and `New.IsMatch.sign_mul_relWeight_nonneg`. There the column
action is the contragredient of the one here, so matched relative weights are opposite.
From the same commit, file `grh/src/Lib/DiscreteSeries/Theta/LocalCorrespondence.lean`,
declarations `New.IsMatch.exists_isMatchedPair_of_relWeight_ne_zero` and
`New.IsMatch.exists_isMatchedPair_of_outer`.

Also adapted from the second half of the closed Tau Ceti pull request
[#56122](https://github.com/TauCetiProject/TauCeti/pull/56122) by tauceti-ai-for-science:
`fockRelWeight`, `two_mul_fockRelWeight`, `IsMatching.fockRelWeight_eq` and its summand lemmas,
here `Int.units_mul_sign_add_eq_of_pos` and `Int.units_mul_sign_add_eq_zero_of_abs_lt`.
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

/-- **The lowest `K`-type weight is the vacuum weight plus the relative weight.** For
the Boolean signs `decide (s a = 1)`, `decide (t c = 1)` recorded by the Fock module,
the weight of the lowest `K`-type at the row `a`, shifted by `-γ + card I' / 2`, is the
vacuum weight `(#{c | decide (s a = 1) = decide (t c = 1)} - #{c | decide (s a = 1) ≠
decide (t c = 1)}) / 2` plus the relative weight `fockRelWeight s t γ l a`. -/
theorem lowestKType_cast_eq_add_fockRelWeight {K : Type*} [Field K] [NeZero (2 : K)]
    (s : I → ℤˣ) (t : I' → ℤˣ) (γ : ℤ) (l : I → ℤ) (a : I) :
    (lowestKType (fun a ↦ decide (s a = 1)) l a : K) - γ + card I' / 2 =
      ((#{c | decide (s a = 1) = decide (t c = 1)} : K) -
        #{c | decide (s a = 1) ≠ decide (t c = 1)}) / 2 +
        (fockRelWeight s t γ l a : K) := by
  have hcard : (#{c | s a = t c} : K) + (#{c | s a ≠ t c} : K) = (card I' : K) := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset I'))
      (p := fun c ↦ s a = t c)
    rw [Finset.card_univ] at h
    have h2 : ((#{c | s a = t c} + #{c | s a ≠ t c} : ℕ) : K) = (card I' : K) :=
      congrArg (Nat.cast (R := K)) h
    push_cast at h2
    exact h2
  rw [lowestKType_congr_sign (s := fun a ↦ decide (s a = 1)) (s' := s) l
    (fun _ ↦ decide_eq_decide.trans Int.units_eq_one_iff_eq_one_iff_eq)]
  simp only [fockRelWeight_def, ne_eq, decide_eq_decide, Int.units_eq_one_iff_eq_one_iff_eq]
    at hcard ⊢
  push_cast
  rw [← hcard]
  field_simp
  ring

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
    rw [Int.units_coe_mul_eq_ite]
    rcases lt_trichotomy (l j) (l r) with h | h | h <;> by_cases he : ε r = ε j <;>
      simp [he, h, h.not_gt, Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos]
  have h_cols : (2 * #{c | ε r ≠ ε' c} : ℤ) = card I' - ∑ c, (ε r : ℤ) * ε' c := by
    push_cast [Fintype.card_eq_sum_ones, card_filter, ← sum_sub_distrib, mul_sum,
      Int.units_coe_mul_eq_ite]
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

/-- **The relative weight is monotone in `l` on rows of one sign.** If the rows `a` and
`b` carry the same sign and `l b < l a`, then the relative weight at `b` is at most the
relative weight at `a`: the lowest `K`-type is dominant. Only the injectivity of `l` and
the parity of the differences `l x - l y` are needed, as for
`TauCeti.isKDominant_lowestKType`. -/
theorem fockRelWeight_le_of_sign_eq (hl : Function.Injective l)
    (hpar : ∀ x y, Even (l x - l y)) {a b : I} (hab : ε a = ε b) (hlt : l b < l a) :
    fockRelWeight ε ε' γ l b ≤ fockRelWeight ε ε' γ l a := by
  have h := isKDominant_iff.1 (isKDominant_lowestKType ε hl hpar) a b hab
    (by simpa using hlt)
  have hcard : #{c : I' | ε b ≠ ε' c} = #{c : I' | ε a ≠ ε' c} := by rw [hab]
  simp only [fockRelWeight_def]
  omega

/-- **The relative weight is monotone in `l` on rows of one sign**, for a `HasGap`
parameter, as in `TauCeti.fockRelWeight_le_of_sign_eq`. -/
theorem DiscreteSeries.HasGap.fockRelWeight_le_of_sign_eq (hg : HasGap gap ε l)
    {a b : I} (hab : ε a = ε b) (hlt : l b < l a) :
    fockRelWeight ε ε' γ l b ≤ fockRelWeight ε ε' γ l a := by
  refine TauCeti.fockRelWeight_le_of_sign_eq hg.injective ?_ hab hlt
  intro x y
  obtain ⟨k, hk⟩ := hg.parity x
  obtain ⟨k', hk'⟩ := hg.parity y
  exact ⟨k - k', by omega⟩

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
    exact Int.units_mul_sign_add_eq_of_pos _ _ _ _ ((abs_nonneg _).trans_lt h_lt)
      ((abs_nonneg _).trans_lt (isMatchedPair_iff.1 h).2)
  have h_row (j : I) (hj : |shiftedEntry γ (card I') l j| < (card I : ℤ) - card I') : F j = 0 := by
    simp only [F, hL]
    exact Int.units_mul_sign_add_eq_zero_of_abs_lt _ _ _ (hj.trans ((le_abs_self _).trans_lt h_lt))
  have h_col (d : I') (hd : |shiftedEntry γ' (card I) m d| < (card I' : ℤ) - card I) :
      G d = 0 := by
    simp only [G, hM]
    exact Int.units_mul_sign_add_eq_zero_of_abs_lt _ _ _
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

/-- **The sign of a relative weight.** Let the gap of the matching be at least `n - n'`, where
`n`, `n'` are the numbers of rows and columns, let `s = ±1`, and let the shifted entry
`l r - 2γ + n'` of the row `r` satisfy `n' - n < s (l r - 2γ + n')`. Then the relative weight at
`r` has the sign `s` or vanishes. -/
theorem units_mul_fockRelWeight_nonneg (r : I) (s : ℤˣ) (hgap : card I - card I' ≤ gap)
    (hr : (card I' : ℤ) - card I < s * shiftedEntry γ (card I') l r) :
    0 ≤ s * fockRelWeight ε ε' γ l r := by
  classical
  -- Write `s L j + n - n' = 2 v j + 1` with `v` injective; at most `v r + 1` rows have
  -- `n' - n < s L j ≤ s L r`. Compare `s` times the sums of `two_mul_fockRelWeight` along `hm`.
  let v (j : I) : ℤ := (s * shiftedEntry γ (card I') l j + ((card I : ℤ) - card I')) / 2
  have h_odd (j : I) :
      s * shiftedEntry γ (card I') l j + ((card I : ℤ) - card I') = 2 * v j + 1 := by
    obtain ⟨k, hk⟩ := hm.right.parity j
    rcases Int.units_eq_one_or s with h | h <;>
      simp only [v, h, shiftedEntry_def, Units.val_one, Units.val_neg, one_mul, neg_mul] <;> omega
  have hv_inj : Function.Injective v := fun i j hij ↦
    shiftedEntry_injective (γ := γ) (m := card I') hm.right.injective <|
      mul_left_cancel₀ s.ne_zero <| by linarith [h_odd i, h_odd j]
  have h_card : (#{j | v j ∈ Icc 0 (v r)} : ℤ) ≤ v r + 1 := by
    have := card_le_card_of_injOn v (s := {j | v j ∈ Icc 0 (v r)}) (t := Icc 0 (v r))
      (fun _ hj ↦ (mem_filter.1 hj).2) hv_inj.injOn
    rw [Int.card_Icc] at this
    have := h_odd r
    omega
  have hr' : -((card I : ℤ) - card I') < s * shiftedEntry γ (card I') l r := by rwa [neg_sub]
  have h_iff (j : I) : v j ∈ Icc 0 (v r) ↔ -((card I : ℤ) - card I') <
      s * shiftedEntry γ (card I') l j ∧
      s * shiftedEntry γ (card I') l j ≤ s * shiftedEntry γ (card I') l r := by
    rw [mem_Icc]; have := h_odd j; have := h_odd r; omega
  have hL i j := (shiftedEntry_sub_shiftedEntry γ (card I') l i j).symm
  let F (j : I) : ℤ := s * ((ε r : ℤ) * ε j * (l j - l r).sign) +
    (if v j ∈ Icc 0 (v r) then 2 else 0) - 1
  let G (c : I') : ℤ := s * ((ε r : ℤ) * ε' c) - 1
  have h_le : ∑ c, G c ≤ ∑ j, F j := by
    refine hm.sum_le_sum F G (fun d j hjd ↦ ?_) (fun j hj ↦ ?_) (fun d _ ↦ ?_)
    · simp only [F, G, hL, h_iff]
      exact sub_le_sub_right (Int.units_mul_le_units_mul_sign_add_ite _ _ _ _ hr'
        (isMatchedPair_iff.1 hjd).2) 1
    · -- Rows of different signs are at least `2 (n - n')` apart by the gap.
      simp only [F, hL, h_iff]
      refine sub_nonneg.2 (Int.one_le_units_mul_sign_add_ite _ _ _ hr' hj fun h_ne ↦ ?_)
      rw [shiftedEntry_sub_shiftedEntry, abs_sub_comm]
      exact le_trans (by omega) (hm.right.gap_le r j h_ne)
    · rcases Int.units_eq_one_or s with h | h <;> rcases Int.units_eq_one_or (ε r) with h' | h' <;>
        rcases Int.units_eq_one_or (ε' d) with h'' | h'' <;> simp [G, h, h', h'']
  have h_two := hm.right.two_mul_fockRelWeight (ε' := ε') (γ := γ) r
  have h_F : ∑ j, F j = s * ∑ j, (ε r : ℤ) * ε j * (l j - l r).sign +
      2 * #{j | v j ∈ Icc 0 (v r)} - card I := by
    simp only [F, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
      mul_one, sum_ite, nsmul_eq_mul]
    ring
  have h_G : ∑ c, G c = s * ∑ c, (ε r : ℤ) * ε' c - card I' := by
    simp [G, sum_sub_distrib, ← mul_sum]
  have h_s := congrArg ((s : ℤ) * ·) h_two
  simp only [mul_add, mul_sub, mul_left_comm (s : ℤ) 2] at h_s
  have := h_odd r; omega

omit hm

/-- **A row of nonzero relative weight is matched.** Let the parameters `l` of the rows and
`m` of the columns match, with gap at least `card I - card I'` in the sense that
`card I - card I' ≤ gap`. If the relative weight `TauCeti.fockRelWeight ε ε' γ l r` of a row
`r` is nonzero, then `r` is matched with a column `c`, and the sign of its relative weight
is the product `ε r * ε' c` of the signs of the row and the column. -/
theorem exists_isMatchedPair_of_fockRelWeight_ne_zero
    (hm : IsMatching gap ε ε' γ' γ l m) (hgap : card I - card I' ≤ gap)
    {r : I} (h_ne : fockRelWeight ε ε' γ l r ≠ 0) :
    ∃ c : I', IsMatchedPair ε ε' γ' γ l m r c ∧
      ((ε r * ε' c : ℤˣ) : ℤ) = (fockRelWeight ε ε' γ l r).sign := by
  classical
  obtain ⟨c, h_pair⟩ | h_free := hm.left_matched_or_central r
  · refine ⟨c, h_pair, ?_⟩
    have h_large : (card I' : ℤ) - card I <
        ((ε r * ε' c : ℤˣ) : ℤ) * shiftedEntry γ (card I') l r := by
      have h2 := (isMatchedPair_iff.1 h_pair).2
      rw [(isMatchedPair_iff.1 h_pair).1] at h2
      have h3 := lt_of_le_of_lt (le_abs_self ((card I' : ℤ) - card I)) h2
      rw [Units.val_mul] at h3 ⊢
      rwa [mul_comm ((ε' c : ℤˣ) : ℤ) ((ε r : ℤˣ) : ℤ)] at h3
    have h_sign : 0 ≤ ((ε r * ε' c : ℤˣ) : ℤ) * fockRelWeight ε ε' γ l r :=
      hm.symm.units_mul_fockRelWeight_nonneg r (ε r * ε' c) hgap h_large
    exact ((Int.sign_eq_units_iff h_ne).2 h_sign).symm
  · -- A central row has relative weight of both signs, hence zero.
    have h1 : (card I' : ℤ) - card I < (1 : ℤˣ) * shiftedEntry γ (card I') l r := by
      simp only [Units.val_one, one_mul]
      have h := abs_lt.1 h_free
      linarith [h.1]
    have h_nonneg : 0 ≤ fockRelWeight ε ε' γ l r := by
      have h := hm.symm.units_mul_fockRelWeight_nonneg r 1 hgap h1
      simpa using h
    have h2 : (card I' : ℤ) - card I < (-1 : ℤˣ) * shiftedEntry γ (card I') l r := by
      simp only [Units.val_neg, Units.val_one, neg_mul, one_mul]
      have h := abs_lt.1 h_free
      linarith [h.2]
    have h_nonpos : fockRelWeight ε ε' γ l r ≤ 0 := by
      have h := hm.symm.units_mul_fockRelWeight_nonneg r (-1) hgap h2
      simpa using h
    exact absurd (le_antisymm h_nonpos h_nonneg) h_ne

/-- **Rows further out are matched.** Let the parameters `l` of the rows and `m` of the
columns match, with `card I - card I' ≤ gap`, and let the row `r` be matched with the column
`c`. A row `r'` of the same sign that lies further out in `l`, in the direction of the sign
`ε r * ε' c` of the variable `(r, c)`, is matched with a column of the sign of `c`, and its
relative weight is at least as large in absolute value. -/
theorem exists_isMatchedPair_of_outer
    (hm : IsMatching gap ε ε' γ' γ l m) (hgap : card I - card I' ≤ gap)
    {r r' : I} {c : I'} (h_pair : IsMatchedPair ε ε' γ' γ l m r c) (h_row : ε r' = ε r)
    (h_out : 0 < ((ε r * ε' c : ℤˣ) : ℤ) * (l r' - l r)) :
    ∃ c' : I', IsMatchedPair ε ε' γ' γ l m r' c' ∧ ε' c' = ε' c ∧
      (fockRelWeight ε ε' γ l r).natAbs ≤ (fockRelWeight ε ε' γ l r').natAbs := by
  -- The shifted entry of `r` is not central, so that of `r'`, which lies further out, is not
  -- central either and has the same sign.
  obtain ⟨h_eq, h_lt⟩ := isMatchedPair_iff.1 h_pair
  rw [h_eq, mul_comm (ε' c)] at h_lt
  have h_far : |(card I' : ℤ) - card I| <
      ((ε r * ε' c : ℤˣ) : ℤ) * shiftedEntry γ (card I') l r' := by
    rw [← shiftedEntry_sub_shiftedEntry γ (card I') l r' r, mul_sub] at h_out
    linarith
  obtain ⟨c', h_pair'⟩ | h_free := hm.left_matched_or_central r'
  · refine ⟨c', h_pair', ?_, ?_⟩
    · have h_sign : ε' c' * ε r' = ε r * ε' c := h_pair'.mul_eq_iff_pos.2 <| by
        rw [(isMatchedPair_iff.1 h_pair').1]
        exact (abs_nonneg _).trans_lt h_far
      rw [h_row, mul_comm] at h_sign
      exact mul_left_cancel h_sign
    · -- The relative weight of `r` has the sign `ε r * ε' c` or vanishes, and the relative weight
      -- is monotone in `l`.
      have h_nonneg := hm.symm.units_mul_fockRelWeight_nonneg r (ε r * ε' c) hgap
        ((le_abs_self _).trans_lt h_lt)
      rcases Int.units_eq_one_or (ε r * ε' c) with h | h <;>
        simp only [h, Units.val_one, Units.val_neg, neg_mul, one_mul] at h_out h_nonneg
      · have := hm.left.fockRelWeight_le_of_sign_eq (ε' := ε') (γ := γ) h_row (by omega)
        omega
      · have := hm.left.fockRelWeight_le_of_sign_eq (ε' := ε') (γ := γ) h_row.symm (by omega)
        omega
  · rw [abs_sub_comm] at h_far
    have := h_far.trans_le ((le_abs_self _).trans_eq (Int.abs_units_mul _ _))
    exact absurd (h_free.trans_le (le_abs_self _)) this.not_gt

end DiscreteSeries.IsMatching

end TauCeti
