/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Basic
public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weights of lowest `K`-types relative to the Fock vacuum

On the Fock module `MvPolynomial (I × I') K` of the dual pair `(U(p, q), U(r, s))`
(`TauCeti/Algebra/Lie/GeneralLinear/Oscillator/DualPair.lean`), with `n` rows `I` of signs `ε`
and `n'` columns `I'` of signs `ε'`, the vacuum has the weight `(#{c | ε r = ε' c} -
#{c | ε r ≠ ε' c}) / 2` at the row `r`. The weight of the lowest `K`-type of a doubled parameter
`l` of the rows, shifted by `-γ + n' / 2`, minus this vacuum weight is the integer
`TauCeti.fockRelWeight ε ε' γ l r = Λ(l) r - γ + #{c | ε r ≠ ε' c}`, where `Λ` is the lowest
`K`-type (`TauCeti.lowestKType`).

For a parameter `m` of the columns matching `l`
(`TauCeti.DiscreteSeries.IsMatching` for the signs `Bool.toUnitsInt ∘ ε'` and
`Bool.toUnitsInt ∘ ε`), the relative weights of matched rows and columns
(`TauCeti.DiscreteSeries.IsMatchedPair`) agree. If the gap of the matching is at least `n - n'`,
then outside the inner block the relative weight of a row has the sign of its centred parameter
`L r = l r - 2γ + n'` or vanishes. These are the weight facts behind the uniqueness of joint
harmonics (`TauCeti/RepresentationTheory/DiscreteSeries/JointHarmonic.lean`).

## Main definitions

* `TauCeti.fockRelWeight`: the weight of the lowest `K`-type of a row relative to the vacuum.

## Main results

* `TauCeti.cast_fockRelWeight`: the relative weight is the shifted lowest `K`-type minus the
  vacuum weight.
* `TauCeti.two_mul_fockRelWeight`: twice the relative weight as a centred entry plus sums of
  signs.
* `TauCeti.DiscreteSeries.IsMatching.fockRelWeight_eq`: matched rows and columns have equal
  relative weights.
* `TauCeti.DiscreteSeries.IsMatching.sign_mul_fockRelWeight_nonneg`: the sign of a relative
  weight.

## References

* Ported from leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC):
  `New.IsMatch.relWeight_eq_neg` and `New.IsMatch.sign_mul_relWeight_nonneg` in
  `src/Lib/DiscreteSeries/Theta/FockJointHarmonics.lean`. There the column action is the
  contragredient of the one here, so matched weights are opposite rather than equal.
-/

public section

namespace TauCeti

open Finset Fintype DiscreteSeries

variable {I I' : Type*} [Fintype I] [Fintype I']

/-! ### Weights relative to the vacuum -/

/-- The weight `Λ(l) r - γ + n' / 2` at the row `r` of the lowest `K`-type of `l` (shifted by
`γ`), minus the weight `(#{c | ε r = ε' c} - #{c | ε r ≠ ε' c}) / 2` of the vacuum there, where
`n'` is the number of columns. It is the integer `Λ(l) r - γ + #{c | ε r ≠ ε' c}`. -/
def fockRelWeight (ε : I → Bool) (ε' : I' → Bool) (γ : ℤ) (l : I → ℤ) (r : I) : ℤ :=
  lowestKType ε l r - γ + #{c | ε r ≠ ε' c}

variable {ε : I → Bool} {ε' : I' → Bool} {γ γ' : ℤ} {l : I → ℤ} {m : I' → ℤ}

/-- `TauCeti.fockRelWeight` unfolded. -/
theorem fockRelWeight_def (r : I) :
    fockRelWeight ε ε' γ l r = lowestKType ε l r - γ + #{c | ε r ≠ ε' c} :=
  (rfl)

/-- The relative weight is the weight `Λ(l) r - γ + n' / 2` of the lowest `K`-type minus the
weight of the vacuum. -/
theorem cast_fockRelWeight {K : Type*} [Field K] [NeZero (2 : K)] (r : I) :
    (fockRelWeight ε ε' γ l r : K) = (lowestKType ε l r : K) - γ + card I' / 2 -
      ((#{c | ε r = ε' c} : K) - #{c | ε r ≠ ε' c}) / 2 := by
  have h_card : (#{c | ε r = ε' c} : K) + #{c | ε r ≠ ε' c} = card I' := by
    rw [← Nat.cast_add, card_filter_add_card_filter_not, card_univ]
  rw [fockRelWeight_def, ← h_card]
  push_cast
  field_simp
  ring

/-- **Twice the relative weight.** If `l` is injective and `l r` has the parity of `n - 1`,
then `2 (Λ(l) r - γ + #{c | ε r ≠ ε' c})` is the centred entry `l r - 2γ + n'` plus
`∑ j, η(r, j) sign (l j - l r) - ∑ c, η(r, c)`, where `η = ±1` is `1` exactly for indices of the
same sign. -/
theorem two_mul_fockRelWeight (hl : Function.Injective l) (r : I)
    (hpar : Even (l r + card I - 1)) :
    2 * fockRelWeight ε ε' γ l r = shiftedEntry γ (card I') l r +
      ∑ j, (((ε r).toUnitsInt * (ε j).toUnitsInt : ℤˣ) : ℤ) * (l j - l r).sign -
        ∑ c, (((ε r).toUnitsInt * (ε' c).toUnitsInt : ℤˣ) : ℤ) := by
  have h_rows : twoRhoOn l (fun a b ↦ ε a ≠ ε b) r - twoRhoOn l (fun a b ↦ ε a = ε b) r =
      ∑ j, (((ε r).toUnitsInt * (ε j).toUnitsInt : ℤˣ) : ℤ) * (l j - l r).sign := by
    simp only [twoRhoOn_def, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Bool.val_toUnitsInt_mul_toUnitsInt]
    rcases lt_trichotomy (l j) (l r) with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg (by omega)]
      by_cases he : ε r = ε j <;> simp [he, h, h.not_gt]
    · simp [h]
    · rw [Int.sign_eq_one_of_pos (by omega)]
      by_cases he : ε r = ε j <;> simp [he, h, h.not_gt]
  have h_cols : (2 * #{c | ε r ≠ ε' c} : ℤ) =
      card I' - ∑ c, (((ε r).toUnitsInt * (ε' c).toUnitsInt : ℤˣ) : ℤ) := by
    simp only [Bool.val_toUnitsInt_mul_toUnitsInt, card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, mul_sum, Fintype.card_eq_sum_ones, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ ↦ ?_
    by_cases he : ε r = ε' c <;> simp [he]
  have h_top := twoRhoOn_top_eq_add l ε r
  rw [fockRelWeight_def, mul_add, mul_sub, two_mul_lowestKType ε hl r hpar, shiftedEntry_def,
    h_cols, ← h_rows]
  linarith

end TauCeti

namespace TauCeti

/-! ### Termwise comparisons for the weights -/

section Summand

open Finset

variable (e₁ e₂ e₃ e₄ : Bool) {k a b x y : ℤ}

/-- The summands of `TauCeti.two_mul_fockRelWeight` at matched pairs `(r, c)` and `(j, d)` agree.
Here `e₁`, `e₂` are the signs of the rows `r`, `j`, and `e₃`, `e₄` those of the columns `c`, `d`,
`a`, `b` the common centred entries of the two pairs. -/
private theorem matched_summand_eq
    (ha : 0 < ((e₁.toUnitsInt * e₃.toUnitsInt : ℤˣ) : ℤ) * a)
    (hb : 0 < ((e₂.toUnitsInt * e₄.toUnitsInt : ℤˣ) : ℤ) * b) :
    ((e₃.toUnitsInt * e₄.toUnitsInt : ℤˣ) : ℤ) * (b - a).sign +
        ((e₁.toUnitsInt * e₄.toUnitsInt : ℤˣ) : ℤ) =
      ((e₁.toUnitsInt * e₂.toUnitsInt : ℤˣ) : ℤ) * (b - a).sign +
        ((e₃.toUnitsInt * e₂.toUnitsInt : ℤˣ) : ℤ) := by
  rcases lt_trichotomy (b - a) 0 with h | h | h <;>
    simp only [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h, Int.sign_zero] <;>
    cases e₁ <;> cases e₂ <;> cases e₃ <;> cases e₄ <;> simp at ha hb ⊢ <;> omega

/-- The summand of `TauCeti.two_mul_fockRelWeight` at an index of the inner block vanishes. Here
`e₁` is the sign of the matched index, `e₃` that of its partner and `a` its centred entry, and
`e₂` is the sign of the inner index and `b` its centred entry. -/
private theorem inner_summand_eq_zero
    (h : |b| < ((e₁.toUnitsInt * e₃.toUnitsInt : ℤˣ) : ℤ) * a) :
    ((e₁.toUnitsInt * e₂.toUnitsInt : ℤˣ) : ℤ) * (b - a).sign +
      ((e₃.toUnitsInt * e₂.toUnitsInt : ℤˣ) : ℤ) = 0 := by
  rw [abs_lt] at h
  rcases lt_trichotomy (b - a) 0 with h' | h' | h' <;>
    simp only [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h', Int.sign_zero] <;>
    cases e₁ <;> cases e₂ <;> cases e₃ <;> simp at h ⊢ <;> omega

/-- The comparison of summands for `TauCeti.DiscreteSeries.IsMatching.sign_mul_fockRelWeight_nonneg`
at a matched pair `(j, d)`. Here `e₁`, `e₂` are the signs of the rows `r`, `j`, and `e₄` that of
the column `d`, `a`, `b` the centred entries of `r`, `j`, `k = n - n'`, and `s a + k = 2 y + 1`,
`s b + k = 2 x + 1`. -/
private theorem matched_summand_le (s : ℤˣ) (ha : -k < s * a)
    (hb : |k| < ((e₂.toUnitsInt * e₄.toUnitsInt : ℤˣ) : ℤ) * b)
    (hx : s * b + k = 2 * x + 1) (hy : s * a + k = 2 * y + 1) :
    s * ((e₁.toUnitsInt * e₄.toUnitsInt : ℤˣ) : ℤ) - 1 ≤
      s * (((e₁.toUnitsInt * e₂.toUnitsInt : ℤˣ) : ℤ) * (b - a).sign) +
        (if x ∈ Icc 0 y then 2 else 0) - 1 := by
  rw [abs_lt] at hb
  simp only [mem_Icc]
  rcases Int.units_eq_one_or s with rfl | rfl <;>
  rcases lt_trichotomy (b - a) 0 with h | h | h <;>
    simp only [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h, Int.sign_zero] <;>
    cases e₁ <;> cases e₂ <;> cases e₄ <;> simp at ha hb hx hy ⊢ <;> split_ifs <;> omega

/-- The comparison of summands for `TauCeti.DiscreteSeries.IsMatching.sign_mul_fockRelWeight_nonneg`
at a row `j` of the inner block. Here `e₁`, `e₂` are the signs of the rows `r`, `j`, `a`, `b` their
centred entries, `k = n - n'`, rows of different signs have centred entries at least `2 k` apart,
and `s a + k = 2 y + 1`, `s b + k = 2 x + 1`. -/
private theorem inner_summand_nonneg (s : ℤˣ) (ha : -k < s * a) (hb : |b| < k)
    (hgap : e₁ ≠ e₂ → 2 * k ≤ |b - a|)
    (hx : s * b + k = 2 * x + 1) (hy : s * a + k = 2 * y + 1) :
    0 ≤ s * (((e₁.toUnitsInt * e₂.toUnitsInt : ℤˣ) : ℤ) * (b - a).sign) +
        (if x ∈ Icc 0 y then 2 else 0) - 1 := by
  rw [abs_lt] at hb
  rw [le_abs'] at hgap
  simp only [mem_Icc]
  rcases Int.units_eq_one_or s with rfl | rfl <;>
  rcases lt_trichotomy (b - a) 0 with h | h | h <;>
    simp only [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h, Int.sign_zero] <;>
    cases e₁ <;> cases e₂ <;> simp at ha hx hy hgap ⊢ <;> split_ifs <;> omega

end Summand

namespace DiscreteSeries.IsMatching

open Finset Fintype

variable {I I' : Type*} [Fintype I] [Fintype I'] {gap : ℕ} {ε : I → Bool} {ε' : I' → Bool}
  {γ γ' : ℤ} {l : I → ℤ} {m : I' → ℤ}
  (hm : IsMatching gap (Bool.toUnitsInt ∘ ε') (Bool.toUnitsInt ∘ ε) γ γ' m l)
include hm

/-- **Matched weights agree.** For matching parameters, the weights relative to the vacuum of the
lowest `K`-types at a matched row and column are equal. -/
theorem fockRelWeight_eq {r : I} {c : I'} (hrc : IsMatchedPair ε ε' γ γ' l m r c) :
    fockRelWeight ε ε' γ l r = fockRelWeight ε' ε γ' m c := by
  -- By `two_mul_fockRelWeight` this is an equality of two sums over the rows and the columns,
  -- which agree termwise along the matching and vanish on the inner blocks.
  obtain ⟨h_eq, h_lt⟩ := isMatchedPair_iff.1 hrc
  let F (j : I) : ℤ := (((ε r).toUnitsInt * (ε j).toUnitsInt : ℤˣ) : ℤ) * (l j - l r).sign +
    (((ε' c).toUnitsInt * (ε j).toUnitsInt : ℤˣ) : ℤ)
  let G (d : I') : ℤ := (((ε' c).toUnitsInt * (ε' d).toUnitsInt : ℤˣ) : ℤ) * (m d - m c).sign +
    (((ε r).toUnitsInt * (ε' d).toUnitsInt : ℤˣ) : ℤ)
  have h_sum : ∑ d, G d = ∑ j, F j := by
    refine hm.sum_eq_sum F G (fun j d hjd ↦ ?_) (fun j hj ↦ ?_) (fun d hd ↦ ?_)
    · rw [isMatchedPair_iff] at hjd
      simp only [F, G, ← shiftedEntry_sub_shiftedEntry γ (card I') l,
        ← shiftedEntry_sub_shiftedEntry γ' (card I) m, ← h_eq, ← hjd.1]
      exact matched_summand_eq _ _ _ _ ((abs_nonneg _).trans_lt h_lt)
        ((abs_nonneg _).trans_lt hjd.2)
    · simp only [F, ← shiftedEntry_sub_shiftedEntry γ (card I') l]
      exact inner_summand_eq_zero _ _ _ (hj.trans ((le_abs_self _).trans_lt h_lt))
    · simp only [G, ← shiftedEntry_sub_shiftedEntry γ' (card I) m]
      exact inner_summand_eq_zero _ _ _
        (hd.trans ((le_abs_self _).trans_lt (isMatchedPair_iff.1 hrc.symm).2))
  have h_row := two_mul_fockRelWeight (ε := ε) (ε' := ε') (γ := γ) hm.right.injective
    r (hm.right.parity r)
  have h_col := two_mul_fockRelWeight (ε := ε') (ε' := ε) (γ := γ') hm.left.injective
    c (hm.left.parity c)
  simp only [F, G, sum_add_distrib] at h_sum
  have : ∑ d, (((ε r).toUnitsInt * (ε' d).toUnitsInt : ℤˣ) : ℤ) =
      ∑ d, (((ε' d).toUnitsInt * (ε r).toUnitsInt : ℤˣ) : ℤ) := by simp only [mul_comm]
  have : ∑ j, (((ε' c).toUnitsInt * (ε j).toUnitsInt : ℤˣ) : ℤ) =
      ∑ j, (((ε j).toUnitsInt * (ε' c).toUnitsInt : ℤˣ) : ℤ) := by simp only [mul_comm]
  linarith

/-- **The sign of a relative weight.** For matching parameters whose gap is at least `n - n'`,
where `n`, `n'` are the numbers of rows and columns, so that rows of different signs are at least
`2 (n - n')` apart, let `s = ±1` and let the centred entry `L r = l r - 2γ + n'` of the row `r`
satisfy `n' - n < s L r`. Then the weight of the lowest `K`-type at `r` relative to the vacuum
has the sign `s` or vanishes. -/
theorem sign_mul_fockRelWeight_nonneg (hgap : card I - card I' ≤ gap) (r : I) (s : ℤˣ)
    (hr : (card I' : ℤ) - card I < s * shiftedEntry γ (card I') l r) :
    0 ≤ s * fockRelWeight ε ε' γ l r := by
  classical
  -- The numbers `s L j + n - n'` are odd and distinct; write them as `2 v j + 1`. At most
  -- `v r + 1` rows have `0 ≤ v j ≤ v r`.
  let v (j : I) : ℤ := (s * shiftedEntry γ (card I') l j + ((card I : ℤ) - card I')) / 2
  have h_odd (j : I) :
      s * shiftedEntry γ (card I') l j + ((card I : ℤ) - card I') = 2 * v j + 1 := by
    obtain ⟨k, hk⟩ := hm.right.parity j
    rcases Int.units_eq_one_or s with h | h <;>
      simp only [v, h, shiftedEntry_def, Units.val_one, Units.val_neg, one_mul, neg_mul] <;> omega
  have hv_inj : Function.Injective v := fun i j hij ↦
    shiftedEntry_injective (γ := γ) (m := card I') hm.right.injective <|
      mul_left_cancel₀ s.ne_zero <| by
        have := h_odd i
        have := h_odd j
        omega
  have h_card : (#{j | v j ∈ Icc 0 (v r)} : ℤ) ≤ v r + 1 := by
    have := card_le_card_of_injOn v (s := {j | v j ∈ Icc 0 (v r)}) (t := Icc 0 (v r))
      (fun _ hj ↦ (mem_filter.1 hj).2) hv_inj.injOn
    rw [Int.card_Icc] at this
    have := h_odd r
    omega
  have hr' : -((card I : ℤ) - card I') < s * shiftedEntry γ (card I') l r := by rwa [neg_sub]
  -- Compare `∑ c, η(r, c)` with `∑ j, η(r, j) sign (l j - l r)` along the matching.
  let F (j : I) : ℤ := s * ((((ε r).toUnitsInt * (ε j).toUnitsInt : ℤˣ) : ℤ) * (l j - l r).sign) +
    (if v j ∈ Icc 0 (v r) then 2 else 0) - 1
  let G (c : I') : ℤ := s * (((ε r).toUnitsInt * (ε' c).toUnitsInt : ℤˣ) : ℤ) - 1
  have h_le : ∑ c, G c ≤ ∑ j, F j := by
    refine hm.sum_le_sum F G (fun j d hjd ↦ ?_) (fun j hj ↦ ?_) (fun d _ ↦ ?_)
    · simp only [F, G, ← shiftedEntry_sub_shiftedEntry γ (card I') l]
      exact matched_summand_le _ _ _ s hr' (isMatchedPair_iff.1 hjd).2 (h_odd j) (h_odd r)
    · -- Rows of different signs are at least `2 (n - n')` apart by the gap.
      simp only [F, ← shiftedEntry_sub_shiftedEntry γ (card I') l]
      refine inner_summand_nonneg _ _ s hr' hj (fun h_ne ↦ ?_) (h_odd j) (h_odd r)
      rw [shiftedEntry_sub_shiftedEntry]
      exact le_trans (by omega) (hm.right.gap_le j r (Bool.toUnitsInt_injective.ne h_ne.symm))
    · rcases Int.units_eq_one_or (s * ((ε r).toUnitsInt * (ε' d).toUnitsInt)) with h | h <;>
        simp [G, ← Units.val_mul, h]
  have h_two := congrArg ((s : ℤ) * ·) <| two_mul_fockRelWeight (ε := ε) (ε' := ε') (γ := γ)
    hm.right.injective r (hm.right.parity r)
  have h_F : ∑ j, F j = s * ∑ j, (((ε r).toUnitsInt * (ε j).toUnitsInt : ℤˣ) : ℤ) *
      (l j - l r).sign + 2 * #{j | v j ∈ Icc 0 (v r)} - card I := by
    simp only [F, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, mul_one,
      sum_ite, nsmul_eq_mul]
    push_cast
    ring
  have h_G : ∑ c, G c = s * ∑ c, (((ε r).toUnitsInt * (ε' c).toUnitsInt : ℤˣ) : ℤ) - card I' := by
    simp [G, sum_sub_distrib, ← mul_sum]
  have h_vr := h_odd r
  simp only [mul_add, mul_sub, mul_left_comm (s : ℤ) 2] at h_two
  omega

end DiscreteSeries.IsMatching

end TauCeti
