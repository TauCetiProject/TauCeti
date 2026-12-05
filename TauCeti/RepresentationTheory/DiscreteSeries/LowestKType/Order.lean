/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.KDominant
public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Basic
import Mathlib.Data.Int.Interval

/-!
# Order preservation and `K`-dominance for `paramAddRho` and `lowestKType`

For any `l : n → ℤ` on a finite index type `n`, `TauCeti.paramAddRho l` is strictly order-preserving
(`TauCeti.paramAddRho_lt_iff`), hence `-paramAddRho l` is `K`-dominant along `l`
(`TauCeti.isKDominant_neg_paramAddRho`). When `l` is injective and all entries have the same parity,
`TauCeti.lowestKType s l` is `K`-dominant along `-l` (`TauCeti.isKDominant_lowestKType`).

## References

* `grh-lean` (<https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207>,
  Apache 2.0, Copyright 2026 Anthropic, PBC): adapted from `HCParam.HasGap.paramAddRho_lt_iff`,
  `isKDominant_neg_paramAddRho`, and `isKDominant_lowestKType` in
  `FlenstedJensenInvariance.lean` (used in `GaussianShape.lean`), generalized to arbitrary `s`.
-/

public section

open Finset

namespace TauCeti

/-- For an injective `l : n → ℤ` whose values all have the same parity, at most `(l a - l b) / 2`
indices have `l`-values in `[l b, l a)`. -/
private theorem two_mul_card_filter_Ico_le {n : Type*} [Fintype n] {l : n → ℤ}
    (hl : Function.Injective l) (hpar : ∀ a b, Even (l a - l b)) {a b : n} (hab : l b ≤ l a) :
    2 * ((univ.filter fun c ↦ l b ≤ l c ∧ l c < l a).card : ℤ) ≤ l a - l b := by
  classical
  -- Each index `c` in the range and each `i < 2` give the value `l c + i` in `[l b, l a)`;
  -- distinct pairs give distinct values because the `l c` are distinct and of the same parity.
  have hinj : ((univ.filter fun c ↦ l b ≤ l c ∧ l c < l a) ×ˢ (univ : Finset (Fin 2))).card ≤
      (Finset.Ico (l b) (l a)).card :=
    card_le_card_of_injOn (fun x ↦ l x.1 + x.2)
      (fun x hx ↦ by obtain ⟨_, _⟩ := hpar a x.1; simp_all; omega)
      (fun x _ y _ hxy ↦ by
        dsimp only at hxy; obtain ⟨_, _⟩ := hpar x.1 y.1
        exact Prod.ext (hl (by omega)) (Fin.ext (by omega)))
  simp only [card_product, card_univ, Fintype.card_fin, Int.card_Ico] at hinj; omega

/-- `paramAddRho l` strictly preserves the order of `l` for every `l : n → ℤ`. -/
theorem paramAddRho_lt_iff {n : Type*} [Fintype n] (l : n → ℤ) (i j : n) :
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

/-- `-paramAddRho l` is `K`-dominant along `l` for every signature `s : n → α` and `l : n → ℤ`. -/
theorem isKDominant_neg_paramAddRho {n α : Type*} [Fintype n] (s : n → α) (l : n → ℤ) :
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
  have h2B : 2 * (B.card : ℤ) ≤ l a - l b := two_mul_card_filter_Ico_le hl hpar hab.le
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

end TauCeti
