/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Oscillator.Highest
public import TauCeti.RepresentationTheory.DiscreteSeries.BlockRule
public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Basic
import Mathlib.Data.Int.Interval

/-!
# Matched parameters and joint harmonics on the Fock module

On the Fock module `MvPolynomial (I × I') K` of the dual pair `(U(p, q), U(r, s))`
(`TauCeti/Algebra/Lie/GeneralLinear/Oscillator/DualPair.lean`), with `n` rows `I` of signs `ε`
and `n'` columns `I'` of signs `ε'`, the theta correspondence of discrete series pairs a doubled
parameter `l = 2λ` of the rows with a doubled parameter `m` of the columns. With integer shifts
`γ`, `γ'`, centre them as `L r = l r - 2γ + n'` and `M c = m c - 2γ' + n`
(`TauCeti.DiscreteSeries.shiftedEntry`).

* The row `r` is **matched** with the column `c` (`TauCeti.DiscreteSeries.IsMatchedPair`) if
  `L r = M c` and `|n - n'| < η L r`, where `η = ±1` is `1` exactly when `r` and `c` have the same
  sign, that is, when the variable `z r c` is even.
* The parameters **match** if both have the gap of the block rule, every row is matched or has
  `|L r| < n - n'`, and every column is matched or has `|M c| < n' - n`. This is
  `TauCeti.DiscreteSeries.IsMatching` for the signs `TauCeti.blockSign ∘ ε'`,
  `TauCeti.blockSign ∘ ε` of the columns and the rows, which is the block rule
  (`TauCeti.DiscreteSeries.isBlockRule_iff_isMatching`).

A matched row has one partner (`TauCeti.DiscreteSeries.IsMatching.col_eq_of_isMatchedPair`), and
the weights of the lowest `K`-types relative to the vacuum
(`TauCeti.fockRelWeight`) of matched rows and columns agree
(`TauCeti.DiscreteSeries.IsMatching.fockRelWeight_eq`). Outside the inner block the weight of a
row has the sign of its centred parameter
(`TauCeti.DiscreteSeries.IsMatching.sign_mul_fockRelWeight_nonneg`).

A **joint harmonic** (`TauCeti.IsJointHarmonic`) is a nonzero polynomial, termwise harmonic for
the rows and for the columns, that is `K`-highest for the rows in the order of `l` and for the
columns in the order of `m`, with the weights `Λ(l) - γ + n' / 2` and `Λ(m) - γ' + n / 2`, where
`Λ` is the lowest `K`-type (`TauCeti.lowestKType`). A **pre-joint harmonic**
(`TauCeti.IsPreJointHarmonic`) is a nonzero polynomial killed by the Laplacians of both sides and
by the compact raising operators of the columns, and `K`-highest of weight `Λ(l) - γ + n' / 2` for
the rows; a joint harmonic is one (`TauCeti.IsJointHarmonic.isPreJointHarmonic`). Exchanging the
rows and the columns preserves matching and joint harmonics
(`TauCeti.DiscreteSeries.IsMatchedPair.symm`, `TauCeti.IsJointHarmonic.rename_swap`).

## Conventions

The actions are those of `TauCeti.fockRowHom` and `TauCeti.fockColHom`, with the shifts `n' / 2`
and `n / 2`. In the convention of a Fock datum `(σ, γ, γ')`, where the row action is shifted by `γ`,
the column action is the contragredient of the one here shifted by `γ'`, and the variable `z r c`
has the sign `σ ε r ε' c`, the row weight `Λ(l)` there is the weight `Λ(l) - γ + n' / 2` here; a
column parameter `l'` and shift `γ'` there are `m = -l'` and `n - γ'` here; and `σ = -1` is
`ε'` replaced by its negation. Under these translations the matching and the joint harmonics
above are those of the datum.

## Main definitions

* `TauCeti.blockSign`: the sign `±1` of a block.
* `TauCeti.DiscreteSeries.IsMatchedPair`: a matched row and column.
* `TauCeti.fockRelWeight`: the weight of the lowest `K`-type of a row relative to the vacuum.
* `TauCeti.IsJointHarmonic`, `TauCeti.IsPreJointHarmonic`: joint and pre-joint harmonics.

## Main results

* `TauCeti.DiscreteSeries.IsMatching.col_eq_of_isMatchedPair`,
  `TauCeti.DiscreteSeries.IsMatching.row_eq_of_isMatchedPair`: matched partners are unique.
* `TauCeti.DiscreteSeries.IsMatching.sum_le_sum`: comparison of sums along the matching.
* `TauCeti.DiscreteSeries.IsMatching.fockRelWeight_eq`: matched rows and columns have equal
  relative weights.
* `TauCeti.DiscreteSeries.IsMatching.sign_mul_fockRelWeight_nonneg`: the sign of a relative
  weight.
* `TauCeti.IsJointHarmonic.rename_swap`, `TauCeti.IsJointHarmonic.isPreJointHarmonic`.

## References

* R. Howe, *Transcending classical invariant theory*, J. Amer. Math. Soc. 2 (1989), 535--552.
* M. Kashiwara and M. Vergne, *On the Segal–Shale–Weil representations and harmonic
  polynomials*, Invent. Math. 44 (1978), 1--47.
* Ported from leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC):
  `New.FockDualPair.IsMatchedPair`, `New.IsMatch`, `New.FockDualPair.IsPreJointHarmonic`,
  `New.IsJointHarmonic` and their swaps in `src/Lib/DiscreteSeries/Theta/FockDualPair.lean`, and
  `New.IsMatch.col_eq_of_isMatchedPair`, `New.IsMatch.sum_cols_le_sum_rows`,
  `New.IsMatch.relWeight_eq_neg` and `New.IsMatch.sign_mul_relWeight_nonneg` in
  `src/Lib/DiscreteSeries/Theta/FockJointHarmonics.lean`. There the column action is the
  contragredient of the one here, so matched weights are opposite rather than equal.
-/

public section

namespace TauCeti

open Finset Fintype

/-! ### Signs of blocks -/

/-- The sign of a block of indices: `1` for the positive block `true` and `-1` for `false`. -/
def blockSign (e : Bool) : ℤˣ :=
  if e then 1 else -1

/-- The positive block has the sign `1`. -/
@[simp]
theorem blockSign_true : blockSign true = 1 := by
  simp [blockSign]

/-- The negative block has the sign `-1`. -/
@[simp]
theorem blockSign_false : blockSign false = -1 := by
  simp [blockSign]

/-- The product of the signs of two blocks is `1` when the blocks agree and `-1` otherwise. -/
theorem blockSign_mul_blockSign (e e' : Bool) :
    blockSign e * blockSign e' = if e = e' then 1 else -1 := by
  cases e <;> cases e' <;> simp

/-- The product of the signs of two blocks, as an integer. -/
theorem coe_blockSign_mul_blockSign (e e' : Bool) :
    ((blockSign e * blockSign e' : ℤˣ) : ℤ) = if e = e' then 1 else -1 := by
  cases e <;> cases e' <;> simp

/-- Two blocks have the same sign exactly when they agree. -/
theorem blockSign_injective : Function.Injective blockSign := by
  intro e e'
  cases e <;> cases e' <;> simp [Units.ext_iff]

end TauCeti

namespace TauCeti.DiscreteSeries

open Finset Fintype

variable {I I' : Type*} [Fintype I] [Fintype I']

/-! ### Matched rows and columns -/

section Matched

variable (ε : I → Bool) (ε' : I' → Bool) (γ γ' : ℤ) (l : I → ℤ) (m : I' → ℤ)

/-- The row `r` is **matched** with the column `c` when the centred entries
`L r = l r - 2γ + n'` and `M c = m c - 2γ' + n` agree and `|n - n'| < η L r`, where `n`, `n'` are
the numbers of rows and columns and `η = ±1` is `1` exactly when `r` and `c` have the same
sign. -/
def IsMatchedPair (r : I) (c : I') : Prop :=
  shiftedEntry γ (card I') l r = shiftedEntry γ' (card I) m c ∧
    |(card I : ℤ) - card I'| <
      (blockSign (ε r) * blockSign (ε' c) : ℤˣ) * shiftedEntry γ (card I') l r

variable {ε ε' γ γ' l m}

/-- `TauCeti.DiscreteSeries.IsMatchedPair` unfolded. -/
theorem isMatchedPair_iff {r : I} {c : I'} :
    IsMatchedPair ε ε' γ γ' l m r c ↔
      shiftedEntry γ (card I') l r = shiftedEntry γ' (card I) m c ∧
        |(card I : ℤ) - card I'| <
          (blockSign (ε r) * blockSign (ε' c) : ℤˣ) * shiftedEntry γ (card I') l r :=
  Iff.rfl

/-- Exchanging the rows and the columns preserves matched pairs. -/
theorem IsMatchedPair.symm {r : I} {c : I'} (h : IsMatchedPair ε ε' γ γ' l m r c) :
    IsMatchedPair ε' ε γ' γ m l c r := by
  obtain ⟨h_eq, h_lt⟩ := h
  exact ⟨h_eq.symm, by rwa [abs_sub_comm, mul_comm (blockSign (ε' c)), ← h_eq]⟩

/-- A matched row is not in the inner block: its centred entry exceeds `|n - n'|` in absolute
value. -/
theorem IsMatchedPair.abs_lt {r : I} {c : I'} (h : IsMatchedPair ε ε' γ γ' l m r c) :
    |(card I : ℤ) - card I'| < |shiftedEntry γ (card I') l r| := by
  refine h.2.trans_le ?_
  rcases Int.units_eq_one_or (blockSign (ε r) * blockSign (ε' c)) with h_s | h_s <;>
    simp [h_s, le_abs_self, neg_le_abs]

end Matched

namespace IsMatching

variable {gap : ℕ} {ε : I → Bool} {ε' : I' → Bool} {γ γ' : ℤ} {l : I → ℤ} {m : I' → ℤ}
  (hm : IsMatching gap (blockSign ∘ ε') (blockSign ∘ ε) γ γ' m l)
include hm

/-- For matching parameters every row is matched with a column or lies in the inner block. -/
theorem exists_isMatchedPair_or_abs_lt (r : I) :
    (∃ c, IsMatchedPair ε ε' γ γ' l m r c) ∨
      |shiftedEntry γ (card I') l r| < (card I : ℤ) - card I' := by
  simpa only [isMatchedPair_iff, Function.comp_apply] using hm.right_matched_or_central r

/-- For matching parameters every column is matched with a row or lies in the inner block. -/
theorem exists_isMatchedPair_or_abs_lt' (c : I') :
    (∃ r, IsMatchedPair ε ε' γ γ' l m r c) ∨
      |shiftedEntry γ' (card I) m c| < (card I' : ℤ) - card I := by
  simpa only [isMatchedPair_iff, Function.comp_apply] using hm.left_matched_or_central c

/-- For matching parameters a row is matched with at most one column. -/
theorem col_eq_of_isMatchedPair {r : I} {c d : I'} (hc : IsMatchedPair ε ε' γ γ' l m r c)
    (hd : IsMatchedPair ε ε' γ γ' l m r d) : c = d :=
  hm.left.injective (by simpa [shiftedEntry_def] using hc.1.symm.trans hd.1)

/-- For matching parameters a column is matched with at most one row. -/
theorem row_eq_of_isMatchedPair {r s : I} {c : I'} (hr : IsMatchedPair ε ε' γ γ' l m r c)
    (hs : IsMatchedPair ε ε' γ γ' l m s c) : r = s :=
  hm.right.injective (by simpa [shiftedEntry_def] using hr.1.trans hs.1.symm)

/-- **Comparison of sums along the matching.** For matching parameters, `∑ c, G c ≤ ∑ r, F r`
provided that `G c ≤ F r` for every matched pair `(r, c)`, `0 ≤ F r` for every row `r` in the
inner block, and `G c ≤ 0` for every column `c` in the inner block. -/
theorem sum_le_sum (F : I → ℤ) (G : I' → ℤ)
    (h_matched : ∀ r c, IsMatchedPair ε ε' γ γ' l m r c → G c ≤ F r)
    (h_row : ∀ r, |shiftedEntry γ (card I') l r| < (card I : ℤ) - card I' → 0 ≤ F r)
    (h_col : ∀ c, |shiftedEntry γ' (card I) m c| < (card I' : ℤ) - card I → G c ≤ 0) :
    ∑ c, G c ≤ ∑ r, F r := by
  classical
  -- Compare both sides with the sum of `F r` over the matched pairs `(r, c)`.
  calc ∑ c, G c ≤ ∑ c, ∑ r, if IsMatchedPair ε ε' γ γ' l m r c then F r else 0 := by
        gcongr with c
        obtain ⟨r, hr⟩ | h_free := hm.exists_isMatchedPair_or_abs_lt' c
        · rw [Finset.sum_eq_single_of_mem r (mem_univ r) fun s _ hs ↦
            ite_eq_right fun hsc ↦ hs (hm.row_eq_of_isMatchedPair hsc hr), ite_eq_left hr]
          exact h_matched r c hr
        · rw [Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun (hr : IsMatchedPair ε ε' γ γ' l m r c) ↦
            absurd (le_abs_self ((card I' : ℤ) - card I)) (by linarith [hr.symm.abs_lt])]
          exact h_col c h_free
    _ = ∑ r, ∑ c, if IsMatchedPair ε ε' γ γ' l m r c then F r else 0 := sum_comm
    _ ≤ ∑ r, F r := by
        gcongr with r
        obtain ⟨c, hc⟩ | h_free := hm.exists_isMatchedPair_or_abs_lt r
        · rw [Finset.sum_eq_single_of_mem c (mem_univ c) fun d _ hd ↦
            ite_eq_right fun hrd ↦ hd (hm.col_eq_of_isMatchedPair hrd hc), ite_eq_left hc]
        · rw [Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun (hc : IsMatchedPair ε ε' γ γ' l m r c) ↦
            absurd (le_abs_self ((card I : ℤ) - card I')) (by linarith [hc.abs_lt])]
          exact h_row r h_free

/-- **Equality of sums along the matching.** For matching parameters, `∑ c, G c = ∑ r, F r`
provided that `G c = F r` for every matched pair `(r, c)` and that `F` and `G` vanish on the
inner blocks. -/
theorem sum_eq_sum (F : I → ℤ) (G : I' → ℤ)
    (h_matched : ∀ r c, IsMatchedPair ε ε' γ γ' l m r c → G c = F r)
    (h_row : ∀ r, |shiftedEntry γ (card I') l r| < (card I : ℤ) - card I' → F r = 0)
    (h_col : ∀ c, |shiftedEntry γ' (card I) m c| < (card I' : ℤ) - card I → G c = 0) :
    ∑ c, G c = ∑ r, F r := by
  have h₁ := hm.sum_le_sum F G (fun r c h ↦ (h_matched r c h).le) (fun r h ↦ (h_row r h).ge)
    (fun c h ↦ (h_col c h).le)
  have h₂ := hm.sum_le_sum (-F) (-G) (fun r c h ↦ by simp [h_matched r c h])
    (fun r h ↦ by simp [h_row r h]) (fun c h ↦ by simp [h_col c h])
  simp only [Pi.neg_apply, sum_neg_distrib, neg_le_neg_iff] at h₂
  exact h₁.antisymm h₂

end IsMatching

end TauCeti.DiscreteSeries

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

/-- **Twice the relative weight.** If `l` is injective with entries of the parity of `n - 1`,
then `2 (Λ(l) r - γ + #{c | ε r ≠ ε' c})` is the centred entry `l r - 2γ + n'` plus
`∑ j, η(r, j) sign (l j - l r) - ∑ c, η(r, c)`, where `η = ±1` is `1` exactly for indices of the
same sign. -/
theorem two_mul_fockRelWeight (hl : Function.Injective l)
    (hpar : ∀ i, Even (l i + card I - 1)) (r : I) :
    2 * fockRelWeight ε ε' γ l r = shiftedEntry γ (card I') l r +
      ∑ j, ((blockSign (ε r) * blockSign (ε j) : ℤˣ) : ℤ) * (l j - l r).sign -
        ∑ c, ((blockSign (ε r) * blockSign (ε' c) : ℤˣ) : ℤ) := by
  have h_rows : twoRhoOn l (fun a b ↦ ε a ≠ ε b) r - twoRhoOn l (fun a b ↦ ε a = ε b) r =
      ∑ j, ((blockSign (ε r) * blockSign (ε j) : ℤˣ) : ℤ) * (l j - l r).sign := by
    simp only [twoRhoOn_def, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [coe_blockSign_mul_blockSign]
    rcases lt_trichotomy (l j) (l r) with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg (by omega)]
      by_cases he : ε r = ε j <;> simp [he, h, h.not_gt]
    · simp [h]
    · rw [Int.sign_eq_one_of_pos (by omega)]
      by_cases he : ε r = ε j <;> simp [he, h, h.not_gt]
  have h_cols : (2 * #{c | ε r ≠ ε' c} : ℤ) =
      card I' - ∑ c, ((blockSign (ε r) * blockSign (ε' c) : ℤˣ) : ℤ) := by
    simp only [coe_blockSign_mul_blockSign, card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, mul_sum, Fintype.card_eq_sum_ones, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ ↦ ?_
    by_cases he : ε r = ε' c <;> simp [he]
  have h_top := twoRhoOn_top_eq_add l ε r
  rw [fockRelWeight_def, mul_add, mul_sub, two_mul_lowestKType ε hl r (hpar r), shiftedEntry_def,
    h_cols, ← h_rows]
  linarith

end TauCeti

namespace TauCeti.DiscreteSeries.IsMatching

open Finset Fintype

variable {I I' : Type*} [Fintype I] [Fintype I'] {gap : ℕ} {ε : I → Bool} {ε' : I' → Bool}
  {γ γ' : ℤ} {l : I → ℤ} {m : I' → ℤ}
  (hm : IsMatching gap (blockSign ∘ ε') (blockSign ∘ ε) γ γ' m l)
include hm

/-- **Matched weights agree.** For matching parameters, the weights relative to the vacuum of the
lowest `K`-types at a matched row and column are equal. -/
theorem fockRelWeight_eq {r : I} {c : I'} (hrc : IsMatchedPair ε ε' γ γ' l m r c) :
    fockRelWeight ε ε' γ l r = fockRelWeight ε' ε γ' m c := by
  -- By `two_mul_fockRelWeight` this is an equality of two sums over the rows and the columns,
  -- which agree termwise along the matching and vanish on the inner blocks.
  let F (j : I) : ℤ := ((blockSign (ε r) * blockSign (ε j) : ℤˣ) : ℤ) * (l j - l r).sign +
    ((blockSign (ε' c) * blockSign (ε j) : ℤˣ) : ℤ)
  let G (d : I') : ℤ := ((blockSign (ε' c) * blockSign (ε' d) : ℤˣ) : ℤ) * (m d - m c).sign +
    ((blockSign (ε r) * blockSign (ε' d) : ℤˣ) : ℤ)
  have h_sum : ∑ d, G d = ∑ j, F j := by
    refine hm.sum_eq_sum F G (fun j d hjd ↦ ?_) (fun j hj ↦ ?_) (fun d hd ↦ ?_)
    · obtain rfl | hjr := eq_or_ne j r
      · obtain rfl := hm.col_eq_of_isMatchedPair hrc hjd
        simp [F, G, mul_comm]
      have h_lr : l j ≠ l r := hm.right.injective.ne hjr
      have h_diff : m d - m c = l j - l r := by
        have := hrc.1
        have := hjd.1
        simp only [shiftedEntry_def] at *
        omega
      have h_r := hrc.2
      have h_j := hjd.2
      have h_abs := abs_nonneg ((card I : ℤ) - card I')
      simp only [F, G, h_diff, coe_blockSign_mul_blockSign, shiftedEntry_def] at *
      generalize |(card I : ℤ) - card I'| = g at *
      generalize ε r = e₁ at *
      generalize ε j = e₂ at *
      generalize ε' c = e₃ at *
      generalize ε' d = e₄ at *
      rcases lt_or_gt_of_ne h_lr with h | h
      · rw [Int.sign_eq_neg_one_of_neg (by omega)]
        cases e₁ <;> cases e₂ <;> cases e₃ <;> cases e₄ <;> simp at * <;> omega
      · rw [Int.sign_eq_one_of_pos (by omega)]
        cases e₁ <;> cases e₂ <;> cases e₃ <;> cases e₄ <;> simp at * <;> omega
    · obtain rfl | hjr := eq_or_ne j r
      · exact absurd hj (not_lt.2 ((le_abs_self _).trans hrc.abs_lt.le))
      have h_lr : l j ≠ l r := hm.right.injective.ne hjr
      have h_r := hrc.2
      have h_abs := abs_lt.1 hj
      have h_le := le_abs_self ((card I : ℤ) - card I')
      simp only [F, coe_blockSign_mul_blockSign, shiftedEntry_def] at *
      generalize |(card I : ℤ) - card I'| = g at *
      generalize ε r = e₁ at *
      generalize ε j = e₂ at *
      generalize ε' c = e₃ at *
      rcases lt_or_gt_of_ne h_lr with h | h
      · rw [Int.sign_eq_neg_one_of_neg (by omega)]
        cases e₁ <;> cases e₂ <;> cases e₃ <;> simp at * <;> omega
      · rw [Int.sign_eq_one_of_pos (by omega)]
        cases e₁ <;> cases e₂ <;> cases e₃ <;> simp at * <;> omega
    · obtain rfl | hdc := eq_or_ne d c
      · exact absurd hd (not_lt.2 ((le_abs_self _).trans hrc.symm.abs_lt.le))
      have h_mc : m d ≠ m c := hm.left.injective.ne hdc
      have h_r := hrc.2
      have h_eq := hrc.1
      have h_abs := abs_lt.1 hd
      have h_le := le_abs_self ((card I' : ℤ) - card I)
      have h_comm := abs_sub_comm ((card I : ℤ)) (card I')
      simp only [G, coe_blockSign_mul_blockSign, shiftedEntry_def] at *
      rw [← h_comm] at h_le
      generalize |(card I : ℤ) - card I'| = g at *
      generalize ε r = e₁ at *
      generalize ε' c = e₃ at *
      generalize ε' d = e₄ at *
      rcases lt_or_gt_of_ne h_mc with h | h
      · rw [Int.sign_eq_neg_one_of_neg (by omega)]
        cases e₁ <;> cases e₃ <;> cases e₄ <;> simp at * <;> omega
      · rw [Int.sign_eq_one_of_pos (by omega)]
        cases e₁ <;> cases e₃ <;> cases e₄ <;> simp at * <;> omega
  have h_row := two_mul_fockRelWeight (ε := ε) (ε' := ε') (γ := γ) hm.right.injective
    hm.right.parity r
  have h_col := two_mul_fockRelWeight (ε := ε') (ε' := ε) (γ := γ') hm.left.injective
    hm.left.parity c
  simp only [F, G, sum_add_distrib] at h_sum
  have : ∑ d, ((blockSign (ε r) * blockSign (ε' d) : ℤˣ) : ℤ) =
      ∑ d, ((blockSign (ε' d) * blockSign (ε r) : ℤˣ) : ℤ) := by simp only [mul_comm]
  have : ∑ j, ((blockSign (ε' c) * blockSign (ε j) : ℤˣ) : ℤ) =
      ∑ j, ((blockSign (ε j) * blockSign (ε' c) : ℤˣ) : ℤ) := by simp only [mul_comm]
  have h_param := hrc.1
  linarith

/-- **The sign of a relative weight.** For matching parameters whose rows of different signs have
entries at least `2n` apart, `n` the number of rows, let `s = ±1` and let the centred entry
`L r = l r - 2γ + n'` of the row `r` satisfy `n' - n < s L r`. Then the weight of the lowest
`K`-type at `r` relative to the vacuum has the sign `s` or vanishes. -/
theorem sign_mul_fockRelWeight_nonneg (hgap : card I ≤ gap) (r : I) (s : ℤˣ)
    (hr : (card I' : ℤ) - card I < s * shiftedEntry γ (card I') l r) :
    0 ≤ s * fockRelWeight ε ε' γ l r := by
  classical
  -- The numbers `s L j + n - n'` are odd and distinct; write them as `2 v j + 1`. At most
  -- `v r + 1` rows have `0 ≤ v j ≤ v r`.
  let v (j : I) : ℤ := (s * shiftedEntry γ (card I') l j + card I - card I') / 2
  have h_odd (j : I) : s * shiftedEntry γ (card I') l j + card I - card I' = 2 * v j + 1 := by
    obtain ⟨k, hk⟩ := hm.right.parity j
    rcases Int.units_eq_one_or s with h | h <;>
      simp only [v, h, shiftedEntry_def, Units.val_one, Units.val_neg, one_mul, neg_mul] <;> omega
  have hv_inj : Function.Injective v := fun i j hij ↦ hm.right.injective <| by
    have hi := h_odd i
    have hj := h_odd j
    rcases Int.units_eq_one_or s with h | h <;>
      simp only [h, shiftedEntry_def, Units.val_one, Units.val_neg, one_mul, neg_mul] at hi hj <;>
      omega
  let S : Finset ℤ := Icc 0 (v r)
  have hvr : 0 ≤ v r := by
    have := h_odd r
    omega
  have h_card : (#{j | v j ∈ S} : ℤ) ≤ v r + 1 := by
    have h_le : #{j | v j ∈ S} ≤ #S :=
      card_le_card_of_injOn v (fun j hj ↦ by simpa using hj) hv_inj.injOn
    have h_S : (#S : ℤ) = v r + 1 := by simp [S, Int.card_Icc]; omega
    omega
  -- Compare `∑ c, η(r, c)` with `∑ j, η(r, j) sign (l j - l r)` along the matching.
  let F (j : I) : ℤ := s * (((blockSign (ε r) * blockSign (ε j) : ℤˣ) : ℤ) * (l j - l r).sign) +
    (if v j ∈ S then 2 else 0) - 1
  let G (c : I') : ℤ := s * ((blockSign (ε r) * blockSign (ε' c) : ℤˣ) : ℤ) - 1
  have h_le : ∑ c, G c ≤ ∑ j, F j := by
    refine hm.sum_le_sum F G (fun j d hjd ↦ ?_) (fun j hj ↦ ?_) (fun d _ ↦ ?_)
    · -- A matched row with `v j` outside `S` lies beyond `r` on the side of its own sign.
      have h_j := hjd.2
      have h_vj := h_odd j
      have h_vr := h_odd r
      have h_abs := le_abs_self ((card I : ℤ) - card I')
      have h_abs' := neg_abs_le ((card I : ℤ) - card I')
      simp only [F, G, S, coe_blockSign_mul_blockSign, shiftedEntry_def] at *
      clear h_card hv_inj
      generalize |(card I : ℤ) - card I'| = g at *
      generalize ε r = e₁ at *
      generalize ε j = e₂ at *
      generalize ε' d = e₄ at *
      rcases lt_trichotomy (l j) (l r) with h | h | h
      · rw [Int.sign_eq_neg_one_of_neg (by omega)]
        rcases Int.units_eq_one_or s with hs | hs <;>
          cases e₁ <;> cases e₂ <;> cases e₄ <;> simp [hs] at * <;> split_ifs at * <;> omega
      · rw [h, sub_self, Int.sign_zero]
        rcases Int.units_eq_one_or s with hs | hs <;>
          cases e₁ <;> cases e₂ <;> cases e₄ <;> simp [hs] at * <;> split_ifs at * <;> omega
      · rw [Int.sign_eq_one_of_pos (by omega)]
        rcases Int.units_eq_one_or s with hs | hs <;>
          cases e₁ <;> cases e₂ <;> cases e₄ <;> simp [hs] at * <;> split_ifs at * <;> omega
    · -- A row of the inner block beyond `r` is close to `r`, so has its sign by the gap.
      have h_vj := h_odd j
      have h_vr := h_odd r
      have h_gap (h_ne : ε j ≠ ε r) : 2 * (card I : ℤ) ≤ |l j - l r| :=
        le_trans (by omega) (hm.right.gap_le j r fun h ↦ h_ne (blockSign_injective h))
      by_cases h_ne : ε j = ε r
      · clear h_card hv_inj
        simp only [F, S, mem_Icc, coe_blockSign_mul_blockSign, h_ne, shiftedEntry_def,
          abs_lt] at *
        rcases lt_trichotomy (l j) (l r) with h | h | h
        · rw [Int.sign_eq_neg_one_of_neg (by omega)]
          rcases Int.units_eq_one_or s with hs | hs <;> simp [hs] at * <;> split_ifs <;> omega
        · obtain rfl := hm.right.injective h
          simp [hvr]
        · rw [Int.sign_eq_one_of_pos (by omega)]
          rcases Int.units_eq_one_or s with hs | hs <;> simp [hs] at * <;> split_ifs <;> omega
      · have h_gap := h_gap h_ne
        clear h_card hv_inj
        simp only [F, S, mem_Icc, coe_blockSign_mul_blockSign, Ne.symm h_ne, shiftedEntry_def,
          abs_lt] at *
        rcases lt_trichotomy (l j) (l r) with h | h | h
        · rw [Int.sign_eq_neg_one_of_neg (by omega), abs_of_neg (by omega)] at *
          rcases Int.units_eq_one_or s with hs | hs <;> simp [hs] at * <;> split_ifs <;> omega
        · exact absurd h (hm.right.injective.ne fun h' ↦ h_ne (h' ▸ rfl))
        · rw [Int.sign_eq_one_of_pos (by omega), abs_of_pos (by omega)] at *
          rcases Int.units_eq_one_or s with hs | hs <;> simp [hs] at * <;> split_ifs <;> omega
    · simp only [G]
      rcases Int.units_eq_one_or (blockSign (ε r) * blockSign (ε' d)) with h | h <;>
        rcases Int.units_eq_one_or s with hs | hs <;> simp [h, hs]
  have h_two := two_mul_fockRelWeight (ε := ε) (ε' := ε') (γ := γ) hm.right.injective
    hm.right.parity r
  have h_F : ∑ j, F j = s * ∑ j, ((blockSign (ε r) * blockSign (ε j) : ℤˣ) : ℤ) *
      (l j - l r).sign + 2 * #{j | v j ∈ S} - card I := by
    simp only [F, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, mul_one,
      sum_ite, nsmul_eq_mul]
    push_cast
    ring
  have h_G : ∑ c, G c = s * ∑ c, ((blockSign (ε r) * blockSign (ε' c) : ℤˣ) : ℤ) - card I' := by
    simp [G, sum_sub_distrib, ← mul_sum]
  have h_vr := h_odd r
  rcases Int.units_eq_one_or s with hs | hs <;> simp only [hs, Units.val_one, Units.val_neg,
    one_mul, neg_mul] at * <;> omega

end TauCeti.DiscreteSeries.IsMatching

namespace TauCeti

open MvPolynomial Matrix Fintype

/-! ### Joint harmonics -/

section JointHarmonic

variable {I I' : Type*} [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I']
  (K : Type*) [Field K] (ε : I → Bool) (ε' : I' → Bool) (γ γ' : ℤ) (l : I → ℤ) (m : I' → ℤ)

/-- A **joint harmonic** for the parameters `l` of the rows and `m` of the columns, with the
shifts `γ`, `γ'`: a nonzero polynomial, termwise harmonic for the rows and for the columns, that
is `K`-highest for the rows in the order of `l` of weight `Λ(l) - γ + n' / 2` and for the columns
in the order of `m` of weight `Λ(m) - γ' + n / 2`, where `Λ` is the lowest `K`-type and `n`, `n'`
are the numbers of rows and columns. -/
structure IsJointHarmonic (P : MvPolynomial (I × I') K) : Prop where
  /-- A joint harmonic is not zero. -/
  ne_zero : P ≠ 0
  /-- No monomial contains two variables of one column from rows of opposite signs. -/
  isRowTermwiseHarmonic : IsRowTermwiseHarmonic ε P
  /-- No monomial contains two variables of one row from columns of opposite signs. -/
  isColTermwiseHarmonic : IsColTermwiseHarmonic ε' P
  /-- The weight for the rows is the lowest `K`-type of `l`, shifted by `-γ + n' / 2`. -/
  isKHighest_fockRowHom : IsKHighest (fockRowHom K ε ε') ε l
    (fun a ↦ (lowestKType ε l a : K) - γ + card I' / 2) P
  /-- The weight for the columns is the lowest `K`-type of `m`, shifted by `-γ' + n / 2`. -/
  isKHighest_fockColHom : IsKHighest (fockColHom K ε ε') ε' m
    (fun c ↦ (lowestKType ε' m c : K) - γ' + card I / 2) P

/-- A **pre-joint harmonic** for the parameters `l` of the rows and `m` of the columns, with the
shift `γ` of the rows: a nonzero polynomial killed by the Laplacians of the rows and of the
columns and by the compact raising operators of the columns in the order of `m`, and `K`-highest
for the rows in the order of `l` of weight `Λ(l) - γ + n' / 2`, where `Λ` is the lowest `K`-type
and `n'` the number of columns. -/
structure IsPreJointHarmonic (P : MvPolynomial (I × I') K) : Prop where
  /-- A pre-joint harmonic is not zero. -/
  ne_zero : P ≠ 0
  /-- The Laplacians of the rows kill `P`. -/
  fockRowLower_eq_zero : ∀ a b, ε a ≠ ε b → fockRowLower K ε ε' a b P = 0
  /-- The Laplacians of the columns kill `P`. -/
  fockColLower_eq_zero : ∀ c d, ε' c ≠ ε' d → fockColLower K ε ε' c d P = 0
  /-- The weight for the rows is the lowest `K`-type of `l`, shifted by `-γ + n' / 2`. -/
  isKHighest_fockRowHom : IsKHighest (fockRowHom K ε ε') ε l
    (fun a ↦ (lowestKType ε l a : K) - γ + card I' / 2) P
  /-- The compact raising operators of the columns, in the order of `m`, kill `P`. -/
  fockColHom_single_eq_zero : ∀ c d, ε' c = ε' d → m d < m c →
    fockColHom K ε ε' (single c d 1) P = 0

variable {K ε ε' γ γ' l m}

/-- A joint harmonic is a pre-joint harmonic. -/
theorem IsJointHarmonic.isPreJointHarmonic {P : MvPolynomial (I × I') K}
    (h : IsJointHarmonic K ε ε' γ γ' l m P) : IsPreJointHarmonic K ε ε' γ l m P where
  ne_zero := h.ne_zero
  fockRowLower_eq_zero _ _ hab := h.isRowTermwiseHarmonic.fockRowLower_eq_zero ε' hab
  fockColLower_eq_zero _ _ hcd := h.isColTermwiseHarmonic.fockColLower_eq_zero ε hcd
  isKHighest_fockRowHom := h.isKHighest_fockRowHom
  fockColHom_single_eq_zero _ _ hcd hm := h.isKHighest_fockColHom.map_single_apply_eq_zero hcd hm

/-- **Exchanging the two members of the pair.** Renaming `z a c` as `z c a` turns a joint
harmonic for `(ε, l, γ)` on the rows and `(ε', m, γ')` on the columns into a joint harmonic with
the rows and the columns exchanged. -/
theorem IsJointHarmonic.rename_swap {P : MvPolynomial (I × I') K}
    (h : IsJointHarmonic K ε ε' γ γ' l m P) :
    IsJointHarmonic K ε' ε γ' γ m l (rename Prod.swap P) where
  ne_zero := (map_ne_zero_iff _ (rename_injective _ Prod.swap_injective)).2 h.ne_zero
  isRowTermwiseHarmonic := h.isColTermwiseHarmonic.rename_swap
  isColTermwiseHarmonic := h.isRowTermwiseHarmonic.rename_swap
  isKHighest_fockRowHom := isKHighest_fockColHom_iff.1 h.isKHighest_fockColHom
  isKHighest_fockColHom := isKHighest_fockColHom_iff.2 <| by
    rw [rename_rename, Prod.swap_swap_eq, rename_id_apply]
    exact h.isKHighest_fockRowHom

end JointHarmonic

end TauCeti
