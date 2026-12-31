/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.KDominant
public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Basic
import Mathlib.Data.Rat.Floor
import TauCeti.Data.Int.Interval

/-!
# Order preservation and `K`-dominance for `paramAddRho` and `lowestKType`

For any `l : n → ℤ` on a finite index type `n`, `TauCeti.paramAddRho l` is strictly order-preserving
(`TauCeti.paramAddRho_lt_iff`), hence injective when `l` is (`TauCeti.paramAddRho_injective`), and
`-paramAddRho l` is `K`-dominant along `l` (`TauCeti.isKDominant_neg_paramAddRho`). When `l` is
injective and all entries have the same parity, `TauCeti.lowestKType s l` is `K`-dominant along `-l`
(`TauCeti.isKDominant_lowestKType`), so `-lowestKType s l` is `K`-dominant along `l`
(`TauCeti.isKDominant_neg_lowestKType`) and `lowestKType s l` is `K`-dominant along any ordering `o`
along which `l` decreases strictly within each `s`-block
(`TauCeti.isKDominant_lowestKType_of_lt_of_eq`).

## References

* `grh-lean` (<https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207>,
  Apache 2.0, Copyright 2026 Anthropic, PBC): adapted from `HCParam.HasGap.paramAddRho_lt_iff`,
  `isKDominant_neg_paramAddRho`, and `isKDominant_lowestKType` in
  `FlenstedJensenInvariance.lean` (used in `GaussianShape.lean`), generalized to arbitrary `s`.
-/

public section

open Finset

namespace TauCeti

/-- `paramAddRho l` strictly preserves the order of `l` for every `l : n → ℤ`. -/
@[simp] theorem paramAddRho_lt_iff {n : Type*} [Fintype n] (l : n → ℤ) (i j : n) :
    paramAddRho l i < paramAddRho l j ↔ l i < l j := by
  have hfwd {a b : n} (hab : l a < l b) : paramAddRho l a < paramAddRho l b := by
    -- `twoRhoOn` for the universal relation increases by at least one, since `b` itself lies in
    -- `(l a, l b]`.
    have h := twoRhoOn_sub_twoRhoOn l (fun _ _ ↦ True) (fun _ ↦ Iff.rfl) hab.le
    have hb : 0 < (univ.filter fun c ↦ True ∧ l a < l c ∧ l c ≤ l b).card :=
      card_pos.mpr ⟨b, by simp [hab]⟩
    simp only [paramAddRho_def]; omega
  refine ⟨fun h ↦ ?_, hfwd⟩
  rcases lt_trichotomy (l i) (l j) with hij | hij | hji
  · exact hij
  · exact absurd (by simp [paramAddRho_def, twoRhoOn_def, hij] : paramAddRho l i = _) h.ne
  · exact absurd (hfwd hji) (not_lt_of_gt h)

/-- If `l : n → ℤ` is injective, then so is `paramAddRho l`. -/
theorem paramAddRho_injective {n : Type*} [Fintype n] {l : n → ℤ} (hl : Function.Injective l) :
    Function.Injective (paramAddRho l) := fun a b hab ↦ hl <| le_antisymm
  (not_lt.1 fun h ↦ ((paramAddRho_lt_iff l b a).2 h).ne' hab)
  (not_lt.1 fun h ↦ ((paramAddRho_lt_iff l a b).2 h).ne hab)

/-- `-paramAddRho l` is `K`-dominant along `l` for every signature `s : n → α` and `l : n → ℤ`. -/
@[simp] theorem isKDominant_neg_paramAddRho {n α : Type*} [Fintype n] (s : n → α) (l : n → ℤ) :
    IsKDominant s l (-paramAddRho l) :=
  isKDominant_iff.mpr fun _ _ _ hab ↦ neg_le_neg ((paramAddRho_lt_iff l _ _).mpr hab).le

/-- For an injective same-parity parameter `l : n → ℤ`, the lowest `K`-type `lowestKType s l` is
`K`-dominant along `-l`. -/
theorem isKDominant_lowestKType {n α : Type*} [Fintype n] [DecidableEq α] (s : n → α) {l : n → ℤ}
    (hl : Function.Injective l) (hpar : ∀ a b, Even (l a - l b)) :
    IsKDominant s (-l) (lowestKType s l) := by
  classical
  rw [isKDominant_iff]; intro a b hs hlt
  have hab : l b < l a := by simpa using hlt
  let B : Finset n := univ.filter fun c ↦ l b ≤ l c ∧ l c < l a
  let B' : Finset n := univ.filter fun c ↦ l b < l c ∧ l c ≤ l a
  -- `B'` is `B` with `b` swapped for `a`.
  have hBB' : B'.card = B.card := by
    have h1 : B' = insert a (B.erase b) := by
      ext c; simp only [B', B, mem_insert, mem_erase, mem_filter, mem_univ, true_and]
      grind [hl.eq_iff]
    rw [h1, card_insert_of_notMem (by simp [B]), card_erase_of_mem (by simp [B, hab]),
      Nat.sub_add_cancel (card_pos.mpr ⟨b, by simp [B, hab]⟩)]
  -- Same-parity `l`-values in `[l b, l a)` are at least `2` apart and lie in `[l b, l a - 2]`.
  have h2B : 2 * (B.card : ℤ) ≤ l a - l b := by
    have hq := Finset.cast_card_le_div_add_one_of_le_sub (K := ℚ) (B.image l) (A := 2)
      (D := ((l a - l b - 2 : ℤ) : ℚ)) (by norm_num)
      (by exact_mod_cast (by omega : -2 ≤ l a - l b - 2))
      (fun m hm n hn hmn ↦ by
        rcases mem_image.mp hm with ⟨c₁, _, rfl⟩; rcases mem_image.mp hn with ⟨c₂, _, rfl⟩
        obtain ⟨_, _⟩ := hpar c₂ c₁; exact_mod_cast (by omega : (2 : ℤ) ≤ l c₂ - l c₁))
      (fun m hm n hn _ ↦ by
        rcases mem_image.mp hm with ⟨c₁, hc₁, rfl⟩; rcases mem_image.mp hn with ⟨c₂, hc₂, rfl⟩
        obtain ⟨_, _⟩ := hpar a c₂; simp only [B, mem_filter, mem_univ, true_and] at hc₁ hc₂
        exact_mod_cast (by omega : l c₂ - l c₁ ≤ l a - l b - 2))
    rw [card_image_of_injective _ hl] at hq
    have hq' : ((2 * (B.card : ℤ) : ℤ) : ℚ) ≤ ((l a - l b : ℤ) : ℚ) := by
      push_cast at hq ⊢; linarith
    exact_mod_cast hq'
  have htop : twoRhoOn l (fun _ _ ↦ True) a - twoRhoOn l (fun _ _ ↦ True) b =
      (B.card : ℤ) + B'.card := by
    simpa [B, B'] using twoRhoOn_sub_twoRhoOn l (fun _ _ ↦ True) (fun _ ↦ Iff.rfl) hab.le
  have hcomp := twoRhoOn_sub_twoRhoOn l (fun x y ↦ s x = s y) (fun _ ↦ by simp [hs]) hab.le
  have hle1 : (univ.filter fun c ↦ s a = s c ∧ l b ≤ l c ∧ l c < l a).card ≤ B.card :=
    card_le_card fun c hc ↦ by simp_all [B]
  have hle2 : (univ.filter fun c ↦ s a = s c ∧ l b < l c ∧ l c ≤ l a).card ≤ B'.card :=
    card_le_card fun c hc ↦ by simp_all [B']
  -- Key inequality: the compact part `2ρ_c` grows from `b` to `a` by at most `2 * #B`, which is
  -- at most half the growth `(l a - l b) + 2 * #B` of `l + 2ρ`.
  have hkey : 2 * (twoRhoOn l (fun x y ↦ s x = s y) a - twoRhoOn l (fun x y ↦ s x = s y) b) ≤
      (l a + twoRhoOn l (fun _ _ ↦ True) a) - (l b + twoRhoOn l (fun _ _ ↦ True) b) := by
    omega
  obtain ⟨_, _⟩ := hpar a b
  simp only [lowestKType_def, paramAddRho_def]; omega

/-- For an injective same-parity parameter `l : n → ℤ`, `-lowestKType s l` is `K`-dominant along
`l`. -/
theorem isKDominant_neg_lowestKType {n α : Type*} [Fintype n] [DecidableEq α] (s : n → α)
    {l : n → ℤ} (hl : Function.Injective l) (hpar : ∀ a b, Even (l a - l b)) :
    IsKDominant s l (-lowestKType s l) :=
  isKDominant_iff.mpr fun a b hs hab ↦ neg_le_neg <|
    isKDominant_iff.mp (isKDominant_lowestKType s hl hpar) b a hs.symm (neg_lt_neg hab)

/-- For an injective same-parity parameter `l : n → ℤ` that decreases strictly along `o` within
each `s`-block, `lowestKType s l` is `K`-dominant along `o`. -/
theorem isKDominant_lowestKType_of_lt_of_eq {n α β : Type*} [Fintype n] [DecidableEq α]
    [LinearOrder β] (s : n → α) {o : n → β} {l : n → ℤ} (hl : Function.Injective l)
    (hpar : ∀ a b, Even (l a - l b)) (hsame : ∀ a b, s a = s b → o a < o b → l b < l a) :
    IsKDominant s o (lowestKType s l) :=
  isKDominant_iff.mpr fun a b hs hab ↦
    isKDominant_iff.mp (isKDominant_lowestKType s hl hpar) a b hs (neg_lt_neg (hsame a b hs hab))

end TauCeti
