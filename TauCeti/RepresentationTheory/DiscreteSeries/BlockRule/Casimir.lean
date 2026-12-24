/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.TwoRho
public import TauCeti.RepresentationTheory.DiscreteSeries.BlockRule
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Data.Finset.Card

/-!
# Sums of squares of matched parameters

Let `l = 2λ` and `l' = 2λ'` be doubled parameters with `n₁ = card ι₁` and `n₂ = card ι₂` entries
satisfying the block rule `TauCeti.DiscreteSeries.IsBlockRule` (equivalently, the signed matching
`TauCeti.DiscreteSeries.IsMatching`) with character shifts `γ, γ'`. Then the shifted entries of
the larger parameter are those of the smaller one together with the doubled block
`[|n₂ - n₁|]`, whose squares sum to `d (d² - 1) / 3` for `d = |n₂ - n₁|`. Hence the sums of
squares of the shifted entries differ by that amount, and in terms of the centred parameters
`u = λ - (γ' - n₂ / 2)` and `u' = λ' - (γ - n₁ / 2)`,

`|u|² - n₁ (n₁² - 1) / 12 + n₁ n₂ (n₁ - n₂) / 4 = |u'|² - n₂ (n₂² - 1) / 12`.

Here `n (n² - 1) / 12` is `|ρ|²` for `gl n` (`TauCeti.sum_rho_sq`).

## Encoding

In the oscillator description of the dual pair, a row and a column are matched when their centred
parameters are opposite, `u = -u'`, since the column group acts through the contragredient.
`IsMatching` is the block-rule-side encoding: matched indices `c : ι₁` and `r : ι₂` have *equal*
shifted entries `shiftedEntry γ' n₂ l c = l c - 2γ' + n₂` and `shiftedEntry γ n₁ l' r`, and
`shiftedEntry γ' n₂ l c / 2` is the centred parameter `u_c`. The two encodings differ by negating
the shifted entries of one side, which replaces its character shift by the rank minus it
(`TauCeti.DiscreteSeries.shiftedEntry_neg`). Since only squares occur, the identities below hold in
either encoding; they are stated in the block-rule encoding, with `γ'` the shift attached to `l`.

Unlike `TauCeti.sum_sq_sub_eq_of_equiv_sum`, which assumes an explicit equivalence
`I ⊕ Fin t ≃ I'` inserting the string, the identities here are derived from the block rule.

## Main results

* `TauCeti.DiscreteSeries.three_mul_sum_sq_doubledBlock`: `3 ∑_{x ∈ [d]} x² = d (d² - 1)` for the
  doubled block.
* `TauCeti.DiscreteSeries.image_twoRhoOn_top`,
  `TauCeti.DiscreteSeries.three_mul_sum_twoRhoOn_top_sq`: for an injective ordering of `N`
  indices, the entries of `2ρ` are the doubled block `[N]`, so `3 ∑ (2ρ)_a² = N (N² - 1)`, that
  is `|ρ|² = N (N² - 1) / 12`.
* `TauCeti.DiscreteSeries.three_mul_sum_sq_sub_of_image_eq_union`: inserting the doubled block
  `[d]` into a finite family of integers adds `d (d² - 1) / 3` to its sum of squares.
* `TauCeti.DiscreteSeries.IsBlockRule.three_mul_sum_sq_sub`,
  `TauCeti.DiscreteSeries.IsMatching.three_mul_sum_sq_sub`: the sums of squares of the shifted
  entries differ by `d (d² - 1) / 3` with `d = n₂ - n₁` of either sign.
* `TauCeti.DiscreteSeries.IsBlockRule.sum_sq_sub_eq`,
  `TauCeti.DiscreteSeries.IsMatching.sum_sq_sub_eq`: the identity of centred parameters above,
  over a field of characteristic zero.

## References

* J.-S. Li, *Theta lifting for unitary representations with nonzero cohomology*,
  Duke Math. J. 61 (1990), 913–937.
* A. Paul, *First occurrence for the dual pairs `(U(p,q), U(r,s))`*,
  Canad. J. Math. 51 (1999), 636–657, Theorem 2.11, for the identity of centred parameters.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/DiscreteSeries/Theta/CasimirComparison.lean`, declarations
`New.three_mul_sum_range_two_mul_sub_sq`, `New.IsMatch.three_mul_sum_sq_sub_of_le`,
`New.IsMatch.three_mul_sum_sq_sub`, `New.FockDualPair.sum_centredParam_sq` and
`New.IsMatch.centred_casimirValue_eq`. `TauCeti.DiscreteSeries.image_twoRhoOn_top` and
`TauCeti.DiscreteSeries.three_mul_sum_twoRhoOn_top_sq` are adapted from
`New.three_mul_sum_sq_of_injOn` and `New.three_mul_sum_twoRho_sq` in
`src/Lib/DiscreteSeries/Theta/CasimirComparison.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`,
Apache 2.0).
-/

public section

namespace TauCeti.DiscreteSeries

open Fintype Finset

/-- The squares of the entries of the doubled block `[d] = (d - 1, d - 3, …, 1 - d)` sum to
`d (d² - 1) / 3`. Since `[d] = 2ρ_d` for `ρ_d = ((d - 1) / 2, …, -(d - 1) / 2)`, this is the doubled
integer form of `TauCeti.sum_rho_sq`. -/
theorem three_mul_sum_sq_doubledBlock (d : ℕ) :
    3 * ∑ x ∈ doubledBlock d, x ^ 2 = (d : ℤ) * ((d : ℤ) ^ 2 - 1) := by
  have h6 := Finset.sum_range_natCast_sq_mul_six (R := ℤ) d
  have h2 := Finset.sum_range_natCast_mul_two (R := ℤ) d
  have hterm (b : ℕ) :
      ((d : ℤ) - 1 - 2 * b) ^ 2 = 4 * (b : ℤ) ^ 2 - 4 * (d - 1) * b + (d - 1) ^ 2 := by
    ring
  rw [doubledBlock_def, sum_image fun a _ b _ hab ↦ by omega]
  simp only [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, Finset.card_range,
    nsmul_eq_mul]
  linear_combination 2 * h6 - 6 * ((d : ℤ) - 1) * h2

/-- For an injective ordering `l` of `N = card n` indices, the entries of
`2ρ = twoRhoOn l (fun _ _ ↦ True)` are the doubled block `[N] = (N - 1, N - 3, …, 1 - N)`. -/
theorem image_twoRhoOn_top {n α : Type*} [Fintype n] [LinearOrder α] {l : n → α}
    (hl : l.Injective) :
    univ.image (twoRhoOn l fun _ _ ↦ True) = doubledBlock (card n) := by
  classical
  have hinj : (twoRhoOn l fun _ _ ↦ True).Injective := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (hl.ne hne) with h | h <;>
    · have := two_le_twoRhoOn_sub_twoRhoOn l (fun _ _ ↦ True) (fun _ ↦ Iff.rfl) trivial trivial h
      omega
  refine eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hz
    have h := abs_twoRhoOn_le_card_sub_one l (fun _ _ ↦ True) a
    exact mem_doubledBlock.2 ⟨by omega, even_twoRhoOn_top_add_card_sub_one hl a⟩
  · rw [card_doubledBlock, card_image_of_injective _ hinj, card_univ]

/-- For an injective ordering `l` of `N = card n` indices, `3 ∑ (2ρ)_a² = N (N² - 1)`, that is
`|ρ|² = N (N² - 1) / 12`. -/
theorem three_mul_sum_twoRhoOn_top_sq {n α : Type*} [Fintype n] [LinearOrder α] {l : n → α}
    (hl : l.Injective) :
    3 * ∑ a, twoRhoOn l (fun _ _ ↦ True) a ^ 2 = (card n : ℤ) * ((card n : ℤ) ^ 2 - 1) := by
  classical
  rw [← three_mul_sum_sq_doubledBlock, ← image_twoRhoOn_top hl, sum_image fun a _ b _ hab ↦ ?_]
  by_contra hne
  rcases lt_or_gt_of_ne (hl.ne hne) with h | h <;>
  · have := two_le_twoRhoOn_sub_twoRhoOn l (fun _ _ ↦ True) (fun _ ↦ Iff.rfl) trivial trivial h
    omega

/-- If the values of an injective family `b` are those of a family `a` together with the doubled
block `[d]`, and `card C + d ≤ card R`, then the squares of `b` and of `a` differ in sum by
`d (d² - 1) / 3`. -/
theorem three_mul_sum_sq_sub_of_image_eq_union {C R : Type*} [Fintype C] [Fintype R]
    {a : C → ℤ} {b : R → ℤ} {d : ℕ} (hcard : card C + d ≤ card R) (hb : b.Injective)
    (hentries : univ.image b = univ.image a ∪ doubledBlock d) :
    3 * (∑ r, b r ^ 2 - ∑ c, a c ^ 2) = (d : ℤ) * ((d : ℤ) ^ 2 - 1) := by
  obtain ⟨hdisj, ha⟩ := Finset.disjoint_and_injOn_of_add_le_card_image_union <| by
    rw [← hentries, card_image_of_injective _ hb, card_univ, card_univ, card_doubledBlock]
    exact hcard
  have hsum : ∑ r, b r ^ 2 = ∑ c, a c ^ 2 + ∑ x ∈ doubledBlock d, x ^ 2 :=
    calc ∑ r, b r ^ 2 = ∑ x ∈ univ.image b, x ^ 2 := (sum_image (f := (· ^ 2)) hb.injOn).symm
      _ = _ := by rw [hentries, sum_union hdisj, sum_image ha]
  rw [hsum, add_sub_cancel_left, three_mul_sum_sq_doubledBlock]

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {gap : ℕ}
  {s : ι₁ → ℤˣ} {t : ι₂ → ℤˣ} {γ γ' : ℤ} {l : ι₁ → ℤ} {l' : ι₂ → ℤ}

/-- Under the block rule, the squares of the shifted entries `l' r - 2γ + card ι₁` and
`l c - 2γ' + card ι₂` differ in sum by `d (d² - 1) / 3`, where `d = card ι₂ - card ι₁` may have
either sign. -/
theorem IsBlockRule.three_mul_sum_sq_sub (h : IsBlockRule gap s t γ γ' l l') :
    3 * (∑ r, shiftedEntry γ (card ι₁) l' r ^ 2 - ∑ c, shiftedEntry γ' (card ι₂) l c ^ 2) =
      ((card ι₂ : ℤ) - card ι₁) * (((card ι₂ : ℤ) - card ι₁) ^ 2 - 1) := by
  rcases le_total (card ι₁) (card ι₂) with hle | hge
  · rw [← Nat.cast_sub hle]
    exact three_mul_sum_sq_sub_of_image_eq_union (by omega)
      (shiftedEntry_injective h.right.injective) (h.entries_of_le hle)
  · have hsub := three_mul_sum_sq_sub_of_image_eq_union (by omega)
      (shiftedEntry_injective h.left.injective) (h.entries_of_ge hge)
    rw [Nat.cast_sub hge] at hsub
    linear_combination -hsub

/-- For matched parameters, the squares of the shifted entries `l' r - 2γ + card ι₁` and
`l c - 2γ' + card ι₂` differ in sum by `d (d² - 1) / 3`, where `d = card ι₂ - card ι₁` may have
either sign. -/
theorem IsMatching.three_mul_sum_sq_sub (h : IsMatching gap s t γ γ' l l') :
    3 * (∑ r, shiftedEntry γ (card ι₁) l' r ^ 2 - ∑ c, shiftedEntry γ' (card ι₂) l c ^ 2) =
      ((card ι₂ : ℤ) - card ι₁) * (((card ι₂ : ℤ) - card ι₁) ^ 2 - 1) :=
  (isBlockRule_iff_isMatching.2 h).three_mul_sum_sq_sub

/-- Under the block rule, the centred parameters `u = λ - (γ' - n₂ / 2)` and
`u' = λ' - (γ - n₁ / 2)`, for `l = 2λ`, `l' = 2λ'`, `n₁ = card ι₁` and `n₂ = card ι₂`, satisfy
`|u|² - n₁ (n₁² - 1) / 12 + n₁ n₂ (n₁ - n₂) / 4 = |u'|² - n₂ (n₂² - 1) / 12` over any field of
characteristic zero. -/
theorem IsBlockRule.sum_sq_sub_eq {F : Type*} [Field F] [CharZero F]
    (h : IsBlockRule gap s t γ γ' l l') :
    ∑ c, ((l c : F) / 2 - ((γ' : F) - (card ι₂ : F) / 2)) ^ 2 -
        (card ι₁ : F) * ((card ι₁ : F) ^ 2 - 1) / 12 +
        (card ι₁ : F) * (card ι₂ : F) * ((card ι₁ : F) - (card ι₂ : F)) / 4 =
      ∑ r, ((l' r : F) / 2 - ((γ : F) - (card ι₁ : F) / 2)) ^ 2 -
        (card ι₂ : F) * ((card ι₂ : F) ^ 2 - 1) / 12 := by
  have hF := congrArg (Int.cast : ℤ → F) h.three_mul_sum_sq_sub
  push_cast [shiftedEntry_def] at hF
  have hterm (x e : ℤ) (m : ℕ) :
      ((x : F) / 2 - ((e : F) - (m : F) / 2)) ^ 2 = ((x : F) - 2 * e + m) ^ 2 / 4 := by
    ring
  simp only [hterm, ← sum_div]
  linear_combination (-1 / 12 : F) * hF

/-- For matched parameters, the centred parameters `u = λ - (γ' - n₂ / 2)` and
`u' = λ' - (γ - n₁ / 2)`, for `l = 2λ`, `l' = 2λ'`, `n₁ = card ι₁` and `n₂ = card ι₂`, satisfy
`|u|² - n₁ (n₁² - 1) / 12 + n₁ n₂ (n₁ - n₂) / 4 = |u'|² - n₂ (n₂² - 1) / 12` over any field of
characteristic zero. -/
theorem IsMatching.sum_sq_sub_eq {F : Type*} [Field F] [CharZero F]
    (h : IsMatching gap s t γ γ' l l') :
    ∑ c, ((l c : F) / 2 - ((γ' : F) - (card ι₂ : F) / 2)) ^ 2 -
        (card ι₁ : F) * ((card ι₁ : F) ^ 2 - 1) / 12 +
        (card ι₁ : F) * (card ι₂ : F) * ((card ι₁ : F) - (card ι₂ : F)) / 4 =
      ∑ r, ((l' r : F) / 2 - ((γ : F) - (card ι₁ : F) / 2)) ^ 2 -
        (card ι₂ : F) * ((card ι₂ : F) ^ 2 - 1) / 12 :=
  (isBlockRule_iff_isMatching.2 h).sum_sq_sub_eq

end TauCeti.DiscreteSeries
