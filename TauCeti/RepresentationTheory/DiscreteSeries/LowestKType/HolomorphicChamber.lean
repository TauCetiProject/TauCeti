/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.HolomorphicWeight
public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Basic
import TauCeti.Data.Finset.Basic
import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Order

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

* **Forward direction**: when `w` is `K`-dominant for `o` and satisfies `HasHolGap ε w γ` with
  `Fintype.card n ≤ γ` and `gap + Fintype.card n ≤ γ + 1`, the parameter `l = holParam o w` lies in
  the holomorphic chamber, satisfies `HasGap gap ε l`, and has `lowestKType ε l = w`.
* **Reverse direction**: for any injective same-parity parameter `l` in the holomorphic chamber,
  `holParam o (lowestKType ε l) = l`; if moreover `HasGap gap ε l`, then `lowestKType ε l` is
  `K`-dominant for `o` and satisfies `HasHolGap ε (lowestKType ε l) (gap + 1)`.

## Main definitions

* `TauCeti.DiscreteSeries.holParam`: the doubled parameter `2 * w + twoRhoOn (-o) (fun _ _ ↦ True)`.

## Main results

* `TauCeti.DiscreteSeries.holParam_apply`, `TauCeti.DiscreteSeries.holParam_parity`: explicit
  formula and parity of `holParam o w`.
* `TauCeti.DiscreteSeries.holParam_add_two_le_of_same_sign`,
  `TauCeti.DiscreteSeries.holParam_lt_of_same_sign`,
  `TauCeti.DiscreteSeries.le_holParam_sub_of_hasHolGap`,
  `TauCeti.DiscreteSeries.holParam_lt_of_hasHolGap`: intra-block monotonicity and cross-block jump
  bounds for `holParam o w`.
* `TauCeti.DiscreteSeries.hasGap_holParam`: `HasGap gap ε (holParam o w)` under the sharp
  thresholds `Fintype.card n ≤ γ` and `gap + Fintype.card n ≤ γ + 1`.
* `TauCeti.DiscreteSeries.holParam_lowestKType_eq`: `holParam o (lowestKType ε l) = l` for any
  injective parity-valid parameter `l` in the holomorphic chamber.
* `TauCeti.DiscreteSeries.lowestKType_holParam`: `lowestKType ε (holParam o w) = w`.
* `TauCeti.DiscreteSeries.isKDominant_lowestKType_of_holChamber`,
  `TauCeti.DiscreteSeries.hasHolGap_lowestKType_of_holChamber`: converse `K`-dominance and
  holomorphic-gap bounds from a holomorphic-chamber `HasGap` parameter.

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

/-- Unfolding `holParam` in terms of `twoRhoOn o`. -/
theorem holParam_apply (o : n → ℤ) (w : n → ℤ) (a : n) :
    holParam o w a = 2 * w a - twoRhoOn o (fun _ _ ↦ True) a := by
  simp [holParam, sub_eq_add_neg]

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
  classical
  have hcard : #{b : n | o b < o a} + #{b : n | o a < o b} + 1 = Fintype.card n := by
    simpa [Finset.filter_image, Finset.card_image_of_injective _ ho] using
      Finset.card_filter_lt_add_card_filter_gt_add_one
        (Finset.mem_image_of_mem o (Finset.mem_univ a))
  refine ⟨w a + #{b : n | o a < o b}, ?_⟩
  rw [holParam_apply_eq_card_sub]
  omega

/-- If `o a < o b`, then `twoRhoOn o (fun _ _ ↦ True) b - twoRhoOn o (fun _ _ ↦ True) a` is at
least `2`. -/
private theorem two_le_twoRhoOn_sub_twoRhoOn {o : n → ℤ} {a b : n} (hab : o a < o b) :
    2 ≤ twoRhoOn o (fun _ _ ↦ True) b - twoRhoOn o (fun _ _ ↦ True) a := by
  rw [twoRhoOn_sub_twoRhoOn o (fun _ _ ↦ True) (fun _ ↦ Iff.rfl) hab.le]
  have h1 : 1 ≤ (univ.filter fun c : n ↦ True ∧ o a ≤ o c ∧ o c < o b).card :=
    Finset.card_pos.mpr ⟨a, by simp [hab]⟩
  have h2 : 1 ≤ (univ.filter fun c : n ↦ True ∧ o a < o c ∧ o c ≤ o b).card :=
    Finset.card_pos.mpr ⟨b, by simp [hab]⟩
  omega

/-- If `o a < o b`, then `twoRhoOn o (fun _ _ ↦ True) b - twoRhoOn o (fun _ _ ↦ True) a` is at
most `2 * (Fintype.card n - 1)`. -/
private theorem twoRhoOn_sub_twoRhoOn_le {o : n → ℤ} {a b : n} (hab : o a < o b) :
    twoRhoOn o (fun _ _ ↦ True) b - twoRhoOn o (fun _ _ ↦ True) a ≤
      2 * ((Fintype.card n : ℤ) - 1) := by
  classical
  rw [twoRhoOn_sub_twoRhoOn o (fun _ _ ↦ True) (fun _ ↦ Iff.rfl) hab.le]
  have h1 : (univ.filter fun c : n ↦ True ∧ o a ≤ o c ∧ o c < o b).card ≤ Fintype.card n - 1 := by
    have hsub : (univ.filter fun c : n ↦ True ∧ o a ≤ o c ∧ o c < o b) ⊆ univ.erase b := by
      intro c hc
      simp only [mem_filter, mem_univ, true_and, mem_erase] at hc ⊢
      exact ⟨fun hcb ↦ (hcb ▸ hc.2).false, trivial⟩
    simpa [Finset.card_erase_of_mem (mem_univ b)] using Finset.card_le_card hsub
  have h2 : (univ.filter fun c : n ↦ True ∧ o a < o c ∧ o c ≤ o b).card ≤ Fintype.card n - 1 := by
    have hsub : (univ.filter fun c : n ↦ True ∧ o a < o c ∧ o c ≤ o b) ⊆ univ.erase a := by
      intro c hc
      simp only [mem_filter, mem_univ, true_and, mem_erase] at hc ⊢
      exact ⟨fun hca ↦ (hca ▸ hc.1).false, trivial⟩
    simpa [Finset.card_erase_of_mem (mem_univ a)] using Finset.card_le_card hsub
  have hcard : 1 ≤ Fintype.card n := Fintype.card_pos_iff.mpr ⟨a⟩
  omega

/-- Within a sign block, a `K`-dominant weight `w` produces a `holParam o w` that decreases
strictly (by at least `2`) along `o`. -/
theorem holParam_add_two_le_of_same_sign {ε : n → ℤˣ} {o w : n → ℤ} (hw : IsKDominant ε o w)
    {a b : n} (hε : ε a = ε b) (hab : o a < o b) :
    holParam o w b + 2 ≤ holParam o w a := by
  have hdom : w b ≤ w a := isKDominant_iff.mp hw a b hε hab
  have hrho := two_le_twoRhoOn_sub_twoRhoOn hab
  rw [holParam_apply, holParam_apply]
  omega

/-- Within a sign block, `holParam o w` decreases strictly along `o` when `w` is `K`-dominant. -/
theorem holParam_lt_of_same_sign {ε : n → ℤˣ} {o w : n → ℤ} (hw : IsKDominant ε o w)
    {a b : n} (hε : ε a = ε b) (hab : o a < o b) :
    holParam o w b < holParam o w a := by
  linarith [holParam_add_two_le_of_same_sign hw hε hab]

/-- Across the sign boundary (`ε a = 1`, `ε b = -1`), a holomorphic gap `γ` yields a lower bound
`2 * (γ - (card n - 1)) ≤ holParam o w b - holParam o w a`. -/
theorem le_holParam_sub_of_hasHolGap {ε : n → ℤˣ} {o w : n → ℤ} (ho : IsPosFirstOrder ε o)
    {γ : ℕ} (hgap : HasHolGap ε w γ) {a b : n} (ha : ε a = 1) (hb : ε b = -1) :
    2 * ((γ : ℤ) - ((Fintype.card n : ℤ) - 1)) ≤ holParam o w b - holParam o w a := by
  have hw : w a + (γ : ℤ) ≤ w b := hasHolGap_iff.mp hgap a b ha hb
  have hrho := twoRhoOn_sub_twoRhoOn_le ((isPosFirstOrder_iff.mp ho).2 a b ha hb)
  rw [holParam_apply, holParam_apply]
  omega

/-- When `Fintype.card n ≤ γ`, `holParam o w` increases strictly across the sign boundary from
`+1` to `-1`. -/
theorem holParam_lt_of_hasHolGap {ε : n → ℤˣ} {o w : n → ℤ} (ho : IsPosFirstOrder ε o)
    {γ : ℕ} (hgap : HasHolGap ε w γ) (hγ : Fintype.card n ≤ γ)
    {a b : n} (ha : ε a = 1) (hb : ε b = -1) :
    holParam o w a < holParam o w b := by
  have h := le_holParam_sub_of_hasHolGap ho hgap ha hb
  omega

/-- **Holomorphic chamber gap theorem (sharp thresholds).** Under `IsPosFirstOrder ε o`,
`IsKDominant ε o w`, and `HasHolGap ε w γ`, if `Fintype.card n ≤ γ` and
`gap + Fintype.card n ≤ γ + 1`, then `holParam o w` satisfies `HasGap gap ε (holParam o w)`. -/
theorem hasGap_holParam {ε : n → ℤˣ} {o w : n → ℤ} (ho : IsPosFirstOrder ε o)
    (hw : IsKDominant ε o w) {gap γ : ℕ} (hgap : HasHolGap ε w γ)
    (hγ_card : Fintype.card n ≤ γ) (hγ_gap : gap + Fintype.card n ≤ γ + 1) :
    HasGap gap ε (holParam o w) where
  injective a b hab := by
    rcases eq_or_ne (ε a) (ε b) with hε | hε
    · rcases lt_trichotomy (o a) (o b) with hlt | heq | hgt
      · exact absurd hab (holParam_lt_of_same_sign hw hε hlt).ne'
      · exact (isPosFirstOrder_iff.mp ho).1 heq
      · exact absurd hab (holParam_lt_of_same_sign hw hε.symm hgt).ne
    · rcases Int.units_eq_one_or (ε a) with ha | ha <;>
        rcases Int.units_eq_one_or (ε b) with hb | hb
      · exact absurd (ha.trans hb.symm) hε
      · exact absurd hab (holParam_lt_of_hasHolGap ho hgap hγ_card ha hb).ne
      · exact absurd hab (holParam_lt_of_hasHolGap ho hgap hγ_card hb ha).ne'
      · exact absurd (ha.trans hb.symm) hε
  parity := holParam_parity (isPosFirstOrder_iff.mp ho).1 w
  gap_le a b hε := by
    rcases Int.units_eq_one_or (ε a) with ha | ha <;>
      rcases Int.units_eq_one_or (ε b) with hb | hb
    · exact absurd (ha.trans hb.symm) hε
    · have h := le_holParam_sub_of_hasHolGap ho hgap ha hb
      rw [abs_sub_comm]
      exact le_trans (by omega) (le_abs_self _)
    · have h := le_holParam_sub_of_hasHolGap ho hgap hb ha
      exact le_trans (by omega) (le_abs_self _)
    · exact absurd (ha.trans hb.symm) hε

/-- **Lowest `K`-type identity in the holomorphic chamber.** If `l : n → ℤ` is injective, has the
parity of `card n - 1`, decreases along `o` within each sign block, and increases from sign `+1`
to sign `-1`, then `holParam o (lowestKType ε l) = l`. -/
theorem holParam_lowestKType_eq {ε : n → ℤˣ} {o l : n → ℤ} (ho : IsPosFirstOrder ε o)
    (hl : Function.Injective l) (hpar : ∀ a : n, Even (l a + Fintype.card n - 1))
    (hsame : ∀ a b : n, ε a = ε b → o a < o b → l b < l a)
    (hcross : ∀ a b : n, ε a = 1 → ε b = -1 → l a < l b) :
    holParam o (lowestKType ε l) = l := by
  obtain ⟨ho_inj, ho_pos⟩ := isPosFirstOrder_iff.mp ho
  have hsame_iff (a b : n) (hε : ε a = ε b) : l b < l a ↔ o a < o b := by
    refine ⟨fun hlt ↦ ?_, hsame a b hε⟩
    rcases lt_trichotomy (o a) (o b) with h | heq | h
    · exact h
    · exact absurd (congrArg l (ho_inj heq)) hlt.ne'
    · exact absurd hlt (hsame b a hε.symm h).asymm
  have hcross_iff (a b : n) (hε : ε a ≠ ε b) : l b < l a ↔ o b < o a := by
    rcases Int.units_eq_one_or (ε a) with ha | ha <;>
      rcases Int.units_eq_one_or (ε b) with hb | hb
    · exact absurd (ha.trans hb.symm) hε
    · exact iff_of_false (hcross a b ha hb).not_gt (ho_pos a b ha hb).not_gt
    · exact iff_of_true (hcross b a hb ha) (ho_pos b a hb ha)
    · exact absurd (ha.trans hb.symm) hε
  funext a
  have hcomp : twoRhoOn l (fun i j ↦ ε i = ε j) a = -twoRhoOn o (fun i j ↦ ε i = ε j) a := by
    simp only [twoRhoOn_def, neg_sub]
    congr 1
    · congr 2; ext b; simp only [mem_filter, mem_univ, true_and]
      exact and_congr_right fun hε ↦ hsame_iff a b hε
    · congr 2; ext b; simp only [mem_filter, mem_univ, true_and]
      exact and_congr_right fun hε ↦ hsame_iff b a hε.symm
  have hnoncomp : twoRhoOn l (fun i j ↦ ε i ≠ ε j) a = twoRhoOn o (fun i j ↦ ε i ≠ ε j) a := by
    simp only [twoRhoOn_def]
    congr 1
    · congr 2; ext b; simp only [mem_filter, mem_univ, true_and]
      exact and_congr_right fun hε ↦ hcross_iff a b hε
    · congr 2; ext b; simp only [mem_filter, mem_univ, true_and]
      exact and_congr_right fun hε ↦ hcross_iff b a hε.symm
  have h2 := two_mul_lowestKType ε hl a (hpar a)
  rw [twoRhoOn_top_eq_add l ε a, hcomp, hnoncomp] at h2
  have hsplit := twoRhoOn_top_eq_add o ε a
  rw [holParam_apply]
  omega

/-- **Inversion of `holParam` by `lowestKType`.** For a `K`-dominant weight `w` with holomorphic
gap `γ ≥ card n`, the lowest `K`-type of `holParam o w` is `w`. -/
theorem lowestKType_holParam {ε : n → ℤˣ} {o w : n → ℤ} (ho : IsPosFirstOrder ε o)
    (hw : IsKDominant ε o w) {γ : ℕ} (hgap : HasHolGap ε w γ) (hγ : Fintype.card n ≤ γ) :
    lowestKType ε (holParam o w) = w := by
  have hg := hasGap_holParam ho hw hgap hγ (gap := 0) (by omega)
  have heq := holParam_lowestKType_eq ho hg.injective hg.parity
    (fun _ _ hε hab ↦ holParam_lt_of_same_sign hw hε hab)
    (fun _ _ ha hb ↦ holParam_lt_of_hasHolGap ho hgap hγ ha hb)
  funext a
  have h := congrFun heq a
  rw [holParam_apply, holParam_apply] at h
  omega

/-- **Converse `K`-dominance in the holomorphic chamber.** Any injective parity-valid parameter
decreasing along `o` within each sign block has `lowestKType ε l` being `K`-dominant for `o`. -/
theorem isKDominant_lowestKType_of_holChamber {ε : n → ℤˣ} {o l : n → ℤ}
    (hl : Function.Injective l) (hpar : ∀ a : n, Even (l a + Fintype.card n - 1))
    (hsame : ∀ a b : n, ε a = ε b → o a < o b → l b < l a) :
    IsKDominant ε o (lowestKType ε l) := by
  have hpar' (a b : n) : Even (l a - l b) := by
    obtain ⟨ka, hka⟩ := hpar a
    obtain ⟨kb, hkb⟩ := hpar b
    exact ⟨ka - kb, by omega⟩
  have hdom := isKDominant_lowestKType ε hl hpar'
  exact isKDominant_iff.mpr fun a b hε hab ↦
    isKDominant_iff.mp hdom a b hε (neg_lt_neg (hsame a b hε hab))

/-- **Converse holomorphic gap in the holomorphic chamber.** For a holomorphic-chamber parameter
satisfying `HasGap gap ε l`, the lowest `K`-type `lowestKType ε l` satisfies
`HasHolGap ε (lowestKType ε l) (gap + 1)`. -/
theorem hasHolGap_lowestKType_of_holChamber {ε : n → ℤˣ} {o l : n → ℤ} {gap : ℕ}
    (ho : IsPosFirstOrder ε o) (hg : HasGap gap ε l)
    (hsame : ∀ a b : n, ε a = ε b → o a < o b → l b < l a)
    (hcross : ∀ a b : n, ε a = 1 → ε b = -1 → l a < l b) :
    HasHolGap ε (lowestKType ε l) (gap + 1) := by
  have heq := holParam_lowestKType_eq ho hg.injective hg.parity hsame hcross
  refine hasHolGap_iff.mpr fun a b ha hb ↦ ?_
  have hgap : 2 * (gap : ℤ) ≤ l b - l a := by
    have h := hg.gap_le a b (by simp [ha, hb])
    have hlt := hcross a b ha hb
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at h
    exact h
  have hrho := two_le_twoRhoOn_sub_twoRhoOn ((isPosFirstOrder_iff.mp ho).2 a b ha hb)
  have hla := congrFun heq a
  have hlb := congrFun heq b
  rw [holParam_apply] at hla hlb
  omega

end TauCeti.DiscreteSeries
