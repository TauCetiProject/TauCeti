/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.HolomorphicWeight
public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Basic
import Mathlib.Order.Prod.Lex.Basic
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Order.Preorder.Finite

/-!
# Holomorphic chamber parameters and lowest `K`-types

For a sign vector `ε : n → ℤˣ` on a finite index type `n` and a positive-first ordering
`o : n → ℤ` (`TauCeti.DiscreteSeries.IsPosFirstOrder`), the **holomorphic chamber** consists of
doubled Harish-Chandra parameters `l : n → ℤ` that decrease strictly along `o` within each sign
block and increase across the sign boundary (`ε a = 1`, `ε b = -1` implies `l a < l b`).

Given a weight `w : n → ℤ`, its holomorphic-chamber doubled parameter is
`TauCeti.DiscreteSeries.holParam o w = 2 * w + twoRhoOn (-o) (fun _ _ ↦ True)`, whose `a`-th entry
is `2 * w a + (#{b | o a < o b} - #{b | o b < o a})`. This file establishes the bidirectional
correspondence between `K`-dominant weights with a holomorphic gap
(`TauCeti.DiscreteSeries.HasHolGap`) and holomorphic-chamber parameters with a cross-sign gap
(`TauCeti.DiscreteSeries.HasGap`):

* **Forward direction**: when `w` is `K`-dominant for an injective `o` and satisfies
  `HasHolGap ε w γ` with `Fintype.card n ≤ γ` and `gap + Fintype.card n ≤ γ + 1`, the parameter
  `l = holParam o w` satisfies `HasGap gap ε l`; when `o` is positive-first, it also satisfies
  `lowestKType ε l = w`.
* **Reverse direction**: for a positive-first ordering `o` (`IsPosFirstOrder ε o`) and any parameter
  `l` in the holomorphic chamber whose entries have the parity of `Fintype.card n - 1`,
  `holParam o (lowestKType ε l) = l`; if moreover `HasGap gap ε l` and `ε a = 1`, `ε b = -1` implies
  `l a < l b`, then `lowestKType ε l` satisfies `HasHolGap ε (lowestKType ε l) (gap + 1)`.

## Main definitions

* `TauCeti.DiscreteSeries.holParam`: the doubled parameter `2 * w + twoRhoOn (-o) (fun _ _ ↦ True)`.

## Main results

* `TauCeti.DiscreteSeries.holParam_def`, `TauCeti.DiscreteSeries.holParam_apply`,
  `TauCeti.DiscreteSeries.holParam_apply_eq_card_sub`, `TauCeti.DiscreteSeries.holParam_parity`:
  unfolding equations and parity of `holParam o w`.
* `TauCeti.DiscreteSeries.injective_of_holChamber`: injectivity of any parameter strictly
  decreasing within each sign block along an injective `o` and strictly increasing across the sign
  boundary.
* `TauCeti.DiscreteSeries.holParam_add_two_le_of_same_sign`,
  `TauCeti.DiscreteSeries.holParam_lt_of_same_sign`,
  `TauCeti.DiscreteSeries.le_holParam_sub_of_hasHolGap`,
  `TauCeti.DiscreteSeries.holParam_lt_of_hasHolGap`: intra-block monotonicity and cross-block jump
  bounds for `holParam o w`.
* `TauCeti.DiscreteSeries.hasGap_holParam`: `HasGap gap ε (holParam o w)` under the sharp
  thresholds `Fintype.card n ≤ γ` and `gap + Fintype.card n ≤ γ + 1`.
* `TauCeti.DiscreteSeries.holParam_lowestKType_eq`: `holParam o (lowestKType ε l) = l` for a
  positive-first ordering `o` (`IsPosFirstOrder ε o`) and any parameter `l` in the holomorphic
  chamber whose entries have the parity of `Fintype.card n - 1`.
* `TauCeti.DiscreteSeries.lowestKType_holParam`: `lowestKType ε (holParam o w) = w` for a
  positive-first ordering `o` (`IsPosFirstOrder ε o`), `K`-dominant `w`, and `γ ≥ card n`.
* `TauCeti.DiscreteSeries.exists_isPosFirstOrder_of_injective`: every injective map `l : n → α`
  into a linear order admits a positive-first ordering `o : n → ℤ` reversing `l` within each sign
  block.
* `TauCeti.DiscreteSeries.hasHolGap_lowestKType_of_holChamber`: converse holomorphic-gap bound
  `HasHolGap ε (lowestKType ε l) (gap + 1)` from `HasGap gap ε l` and the cross-sign inequality.

## References

* Harish-Chandra, *Representations of semisimple Lie groups. IV–VI*, Amer. J. Math. 77–78
  (1955–1956), and A. W. Knapp, *Representation Theory of Semisimple Groups*, Chapter VI, for
  holomorphic discrete series and their lowest `K`-types.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `grh/src/Lib/DiscreteSeries/Holomorphic/ModelFunction.lean`, declarations
  `New.hasLargeGap_and_order_of_hasHolGap` and `New.lowestKType_eq_of_order`, generalized to
  arbitrary gap thresholds `gap` and augmented with the reverse holomorphic-chamber
  characterization.
-/

public section

open Finset

namespace TauCeti.DiscreteSeries

variable {n : Type*} [Fintype n]

/-- The doubled Harish-Chandra parameter `l = 2 w + 2 ρ(-o)` attached to an ordering `o : n → ℤ`
and a weight `w : n → ℤ`. Its `a`-th entry is `2 * w a + (#{b | o a < o b} - #{b | o b < o a})`. -/
def holParam (o : n → ℤ) (w : n → ℤ) : n → ℤ :=
  2 * w + twoRhoOn (-o) (fun _ _ ↦ True)

/-- Unfolding lemma for `holParam`. -/
theorem holParam_def (o w : n → ℤ) :
    holParam o w = 2 * w + twoRhoOn (-o) (fun _ _ ↦ True) :=
  (rfl)

/-- Pointwise unfolding of `holParam` in terms of `twoRhoOn o`. -/
theorem holParam_apply (o : n → ℤ) (w : n → ℤ) (a : n) :
    holParam o w a = 2 * w a - twoRhoOn o (fun _ _ ↦ True) a := by
  simp [holParam_def, sub_eq_add_neg]

/-- Explicit count formula for `holParam o w a`. -/
theorem holParam_apply_eq_card_sub (o : n → ℤ) (w : n → ℤ) (a : n) :
    holParam o w a =
      2 * w a + ((univ.filter fun b : n ↦ o a < o b).card : ℤ) -
        (univ.filter fun b : n ↦ o b < o a).card := by
  rw [holParam_apply, twoRhoOn_def]
  simp only [true_and]
  omega

/-- For any injective ordering `o`, every entry of `holParam o w` has the parity of `card n - 1`. -/
theorem holParam_parity {o : n → ℤ} (ho : Function.Injective o) (w : n → ℤ) (a : n) :
    Even (holParam o w a + Fintype.card n - 1) := by
  have hrho := even_twoRhoOn_top_add_card_sub_one (neg_injective.comp ho) a
  have heq : holParam o w a + Fintype.card n - 1 =
      2 * w a + (twoRhoOn (-o) (fun _ _ ↦ True) a + Fintype.card n - 1) := by
    rw [holParam_def]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.ofNat_apply]
    omega
  rw [heq]
  exact (even_two_mul (w a)).add hrho

omit [Fintype n] in
/-- Any map `l : n → β` that decreases strictly along an injective ordering `o` within each sign
block of `ε : n → ℤˣ` and increases strictly across the sign boundary is injective. -/
theorem injective_of_holChamber {α β : Type*} [LinearOrder α] [Preorder β]
    {ε : n → ℤˣ} {o : n → α} {l : n → β} (ho : Function.Injective o)
    (hsame : ∀ a b : n, ε a = ε b → o a < o b → l b < l a)
    (hcross : ∀ a b : n, ε a = 1 → ε b = -1 → l a < l b) :
    Function.Injective l := by
  intro a b hab
  rcases eq_or_ne (ε a) (ε b) with hε | hε
  · rcases lt_trichotomy (o a) (o b) with hlt | heq | hgt
    · exact absurd hab (hsame a b hε hlt).ne'
    · exact ho heq
    · exact absurd hab (hsame b a hε.symm hgt).ne
  · rcases Int.units_eq_one_neg_or_neg_one hε with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact absurd hab (hcross a b ha hb).ne
    · exact absurd hab (hcross b a hb ha).ne'

/-- Within an `ε`-block, a `K`-dominant weight `w` produces a `holParam o w` that decreases
strictly (by at least `2`) along `o`. -/
theorem holParam_add_two_le_of_same_sign {α : Type*} {ε : n → α} {o w : n → ℤ}
    (hw : IsKDominant ε o w) {a b : n} (hε : ε a = ε b) (hab : o a < o b) :
    holParam o w b + 2 ≤ holParam o w a := by
  have hdom : w b ≤ w a := isKDominant_iff.mp hw a b hε hab
  have hrho := two_le_twoRhoOn_sub_twoRhoOn o (fun _ _ ↦ True) (fun _ ↦ Iff.rfl) trivial trivial hab
  rw [holParam_apply, holParam_apply]
  omega

/-- Within an `ε`-block, `holParam o w` decreases strictly along `o` when `w` is `K`-dominant. -/
theorem holParam_lt_of_same_sign {α : Type*} {ε : n → α} {o w : n → ℤ} (hw : IsKDominant ε o w)
    {a b : n} (hε : ε a = ε b) (hab : o a < o b) :
    holParam o w b < holParam o w a := by
  linarith [holParam_add_two_le_of_same_sign hw hε hab]

/-- Across the sign boundary (`ε a = 1`, `ε b = -1`), a holomorphic gap `γ` yields a lower bound
`2 * (γ - (card n - 1)) ≤ holParam o w b - holParam o w a`, for any ordering `o`. -/
theorem le_holParam_sub_of_hasHolGap {ε : n → ℤˣ} {o w : n → ℤ}
    {γ : ℕ} (hgap : HasHolGap ε w γ) {a b : n} (ha : ε a = 1) (hb : ε b = -1) :
    2 * ((γ : ℤ) - ((Fintype.card n : ℤ) - 1)) ≤ holParam o w b - holParam o w a := by
  have hw : w a + (γ : ℤ) ≤ w b := hasHolGap_iff.mp hgap a b ha hb
  have hrho := twoRhoOn_sub_twoRhoOn_le o (fun _ _ ↦ True) b a
  rw [holParam_apply, holParam_apply]
  omega

/-- When `Fintype.card n ≤ γ`, `holParam o w` increases strictly across the sign boundary from
`+1` to `-1`, for any ordering `o`. -/
theorem holParam_lt_of_hasHolGap {ε : n → ℤˣ} {o w : n → ℤ}
    {γ : ℕ} (hgap : HasHolGap ε w γ) (hγ : Fintype.card n ≤ γ)
    {a b : n} (ha : ε a = 1) (hb : ε b = -1) :
    holParam o w a < holParam o w b := by
  have h := le_holParam_sub_of_hasHolGap (o := o) hgap ha hb
  omega

/-- **Holomorphic chamber gap theorem (sharp thresholds).** For an injective ordering `o`,
`IsKDominant ε o w`, and `HasHolGap ε w γ`, if `Fintype.card n ≤ γ` and
`gap + Fintype.card n ≤ γ + 1`, then `holParam o w` satisfies `HasGap gap ε (holParam o w)`. -/
theorem hasGap_holParam {ε : n → ℤˣ} {o w : n → ℤ} (ho : Function.Injective o)
    (hw : IsKDominant ε o w) {gap γ : ℕ} (hgap : HasHolGap ε w γ)
    (hγ_card : Fintype.card n ≤ γ) (hγ_gap : gap + Fintype.card n ≤ γ + 1) :
    HasGap gap ε (holParam o w) where
  injective := injective_of_holChamber ho
    (fun _ _ hε hab ↦ holParam_lt_of_same_sign hw hε hab)
    (fun _ _ ha hb ↦ holParam_lt_of_hasHolGap hgap hγ_card ha hb)
  parity := holParam_parity ho w
  gap_le a b hε := by
    rcases Int.units_eq_one_neg_or_neg_one hε with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have h := le_holParam_sub_of_hasHolGap (o := o) hgap ha hb
      rw [abs_sub_comm]
      exact le_trans (by omega) (le_abs_self _)
    · have h := le_holParam_sub_of_hasHolGap (o := o) hgap hb ha
      exact le_trans (by omega) (le_abs_self _)

/-- **Lowest `K`-type identity in the holomorphic chamber.** For a positive-first ordering `o`
(`IsPosFirstOrder ε o`), if `l : n → ℤ` has the parity of `card n - 1`, decreases strictly along `o`
within each sign block, and increases from sign `+1` to sign `-1`, then
`holParam o (lowestKType ε l) = l`. -/
theorem holParam_lowestKType_eq {ε : n → ℤˣ} {o l : n → ℤ} (ho : IsPosFirstOrder ε o)
    (hpar : ∀ a : n, Even (l a + Fintype.card n - 1))
    (hsame : ∀ a b : n, ε a = ε b → o a < o b → l b < l a)
    (hcross : ∀ a b : n, ε a = 1 → ε b = -1 → l a < l b) :
    holParam o (lowestKType ε l) = l := by
  obtain ⟨ho_inj, ho_pos⟩ := isPosFirstOrder_iff.mp ho
  have hl : Function.Injective l := injective_of_holChamber ho_inj hsame hcross
  have hsame_iff (a b : n) (hε : ε a = ε b) : l b < l a ↔ (-o) b < (-o) a := by
    simp only [Pi.neg_apply, neg_lt_neg_iff]
    refine ⟨fun hlt ↦ ?_, hsame a b hε⟩
    rcases lt_trichotomy (o a) (o b) with h | heq | h
    · exact h
    · exact absurd (congrArg l (ho_inj heq)) hlt.ne'
    · exact absurd hlt (hsame b a hε.symm h).asymm
  have hcross_iff (a b : n) (hε : ε a ≠ ε b) : l b < l a ↔ o b < o a := by
    rcases Int.units_eq_one_neg_or_neg_one hε with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact iff_of_false (hcross a b ha hb).not_gt (ho_pos a b ha hb).not_gt
    · exact iff_of_true (hcross b a hb ha) (ho_pos b a hb ha)
  funext a
  have hcomp : twoRhoOn l (fun i j ↦ ε i = ε j) a = -twoRhoOn o (fun i j ↦ ε i = ε j) a := by
    rw [← twoRhoOn_neg]
    exact twoRhoOn_eq_of_lt_iff (fun b hε ↦ hsame_iff a b hε) (fun b hε ↦ hsame_iff b a hε.symm)
  have hnoncomp : twoRhoOn l (fun i j ↦ ε i ≠ ε j) a = twoRhoOn o (fun i j ↦ ε i ≠ ε j) a :=
    twoRhoOn_eq_of_lt_iff (fun b hε ↦ hcross_iff a b hε) (fun b hε ↦ hcross_iff b a hε.symm)
  have h2 := two_mul_lowestKType ε hl a (hpar a)
  rw [twoRhoOn_top_eq_add l ε a, hcomp, hnoncomp] at h2
  have hsplit := twoRhoOn_top_eq_add o ε a
  rw [holParam_apply]
  omega

/-- **Inversion of `holParam` by `lowestKType`.** For a positive-first ordering `o`
(`IsPosFirstOrder ε o`) and a `K`-dominant weight `w` with holomorphic gap `γ ≥ card n`, the
lowest `K`-type of `holParam o w` is `w`. -/
theorem lowestKType_holParam {ε : n → ℤˣ} {o w : n → ℤ} (ho : IsPosFirstOrder ε o)
    (hw : IsKDominant ε o w) {γ : ℕ} (hgap : HasHolGap ε w γ) (hγ : Fintype.card n ≤ γ) :
    lowestKType ε (holParam o w) = w := by
  have hg := hasGap_holParam (isPosFirstOrder_iff.mp ho).1 hw hgap hγ (gap := 0) (by omega)
  have heq := holParam_lowestKType_eq ho hg.parity
    (fun _ _ hε hab ↦ holParam_lt_of_same_sign hw hε hab)
    (fun _ _ ha hb ↦ holParam_lt_of_hasHolGap hgap hγ ha hb)
  funext a
  have h := congrFun heq a
  rw [holParam_apply, holParam_apply] at h
  omega

omit [Fintype n] in
/-- Every injective map `l : n → α` from a finite type into a linear order admits a positive-first
ordering `o : n → ℤ` for `ε` that strictly reverses `l` within each sign block. -/
theorem exists_isPosFirstOrder_of_injective {α : Type*} [Finite n] [LinearOrder α]
    {ε : n → ℤˣ} {l : n → α} (hl : Function.Injective l) :
    ∃ o : n → ℤ, IsPosFirstOrder ε o ∧ ∀ a b : n, ε a = ε b → (o a < o b ↔ l b < l a) := by
  let f : n → ℕ ×ₗ αᵒᵈ := fun i ↦ toLex (if ε i = 1 then 0 else 1, OrderDual.toDual (l i))
  obtain ⟨g, hg_inj, hg_lt⟩ := TauCeti.exists_injective_nat_lt_of_apply_lt f
  refine ⟨fun i ↦ (g i : ℤ), isPosFirstOrder_iff.mpr ⟨Nat.cast_injective.comp hg_inj, ?_⟩, ?_⟩
  · intro a b ha hb
    have hlt : f a < f b := Prod.Lex.toLex_lt_toLex.mpr <| Or.inl (by simp [ha, hb])
    exact Int.ofNat_lt.mpr (hg_lt a b hlt)
  · intro a b hε
    have hback : ∀ x y : n, ε x = ε y → l y < l x → (g x : ℤ) < (g y : ℤ) := fun x y hxy hlt ↦
      Int.ofNat_lt.mpr <| hg_lt x y <|
        Prod.Lex.toLex_lt_toLex.mpr <| Or.inr ⟨by simp [hxy], hlt⟩
    refine ⟨fun hlt ↦ ?_, hback a b hε⟩
    rcases lt_trichotomy (l b) (l a) with h | heq | h
    · exact h
    · exact absurd (congrArg g (hl heq)) (Int.ofNat_lt.mp hlt).ne'
    · exact absurd hlt (hback b a hε.symm h).asymm

/-- **Converse holomorphic gap in the holomorphic chamber.** For any `HasGap gap ε l` parameter
that increases across the sign boundary (`ε a = 1`, `ε b = -1` implies `l a < l b`), the lowest
`K`-type `lowestKType ε l` satisfies `HasHolGap ε (lowestKType ε l) (gap + 1)`. -/
theorem hasHolGap_lowestKType_of_holChamber {ε : n → ℤˣ} {l : n → ℤ} {gap : ℕ}
    (hg : HasGap gap ε l) (hcross : ∀ a b : n, ε a = 1 → ε b = -1 → l a < l b) :
    HasHolGap ε (lowestKType ε l) (gap + 1) := by
  obtain ⟨o, ho, hsame⟩ := exists_isPosFirstOrder_of_injective (ε := ε) hg.injective
  have heq := holParam_lowestKType_eq ho hg.parity (fun a b hε ↦ (hsame a b hε).mp) hcross
  refine hasHolGap_iff.mpr fun a b ha hb ↦ ?_
  have hgap : 2 * (gap : ℤ) ≤ l b - l a := by
    have h := hg.gap_le a b (by simp [ha, hb])
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hcross a b ha hb))] at h
    exact h
  have hrho := two_le_twoRhoOn_sub_twoRhoOn o (fun _ _ ↦ True) (fun _ ↦ Iff.rfl)
    trivial trivial ((isPosFirstOrder_iff.mp ho).2 a b ha hb)
  have hla := congrFun heq a
  have hlb := congrFun heq b
  rw [holParam_apply] at hla hlb
  omega

end TauCeti.DiscreteSeries
