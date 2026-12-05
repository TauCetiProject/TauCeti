/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.KDominant
public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType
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

/-- `paramAddRho l` strictly preserves the order of `l` for every `l : n → ℤ`. -/
theorem paramAddRho_lt_iff {n : Type*} [Fintype n] (l : n → ℤ) (i j : n) :
    paramAddRho l i < paramAddRho l j ↔ l i < l j := by
  have hfwd {a b : n} (hab : l a < l b) : paramAddRho l a < paramAddRho l b := by
    have hlt : (univ.filter fun c ↦ True ∧ l c < l a).card <
        (univ.filter fun c ↦ True ∧ l c < l b).card :=
      card_lt_card ⟨fun c hc ↦ by simp_all [lt_trans _ hab],
        fun h ↦ lt_irrefl (l a) (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ a, trivial, hab⟩))).2.2⟩
    have hgt : (univ.filter fun c ↦ True ∧ l b < l c).card <
        (univ.filter fun c ↦ True ∧ l a < l c).card :=
      card_lt_card ⟨fun c hc ↦ by simp_all [lt_trans hab],
        fun h ↦ lt_irrefl (l b) (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ b, trivial, hab⟩))).2.2⟩
    simp only [paramAddRho_def, twoRhoOn_def]; omega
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
  have hBB' : B'.card = B.card := by
    have h1 : B' = insert a (B.erase b) := by
      ext c; simp only [B', B, mem_insert, mem_erase, mem_filter, mem_univ, true_and]
      grind [hl.eq_iff]
    rw [h1, card_insert_of_notMem (by simp [B]), card_erase_of_mem (by simp [B, hab]),
      Nat.sub_add_cancel (card_pos.mpr ⟨b, by simp [B, hab]⟩)]
  have h2B : 2 * (B.card : ℤ) ≤ l a - l b := by
    have hinj : (B ×ˢ (univ : Finset (Fin 2))).card ≤ (Finset.Ico (l b) (l a)).card :=
      card_le_card_of_injOn (fun x ↦ l x.1 + x.2)
        (fun x hx ↦ by obtain ⟨_, _⟩ := hpar a x.1; simp_all [B]; omega)
        (fun x _ y _ hxy ↦ by
          dsimp only at hxy; obtain ⟨_, _⟩ := hpar x.1 y.1
          exact Prod.ext (hl (by omega)) (Fin.ext (by omega)))
    simp only [card_product, card_univ, Fintype.card_fin, Int.card_Ico] at hinj; omega
  have hrho (r : n → n → Prop) [DecidableRel r] (hr : ∀ c, r a c ↔ r b c) :
      twoRhoOn l r a - twoRhoOn l r b = ((B.filter (r a)).card : ℤ) + (B'.filter (r a)).card := by
    have hL : (univ.filter fun c ↦ r a c ∧ l c < l a) =
        (univ.filter fun c ↦ r b c ∧ l c < l b) ∪ B.filter (r a) := by
      ext c; simp only [B, mem_union, mem_filter, mem_univ, true_and, ← hr]; grind
    have hR : (univ.filter fun c ↦ r b c ∧ l b < l c) =
        (univ.filter fun c ↦ r a c ∧ l a < l c) ∪ B'.filter (r a) := by
      ext c; simp only [B', mem_union, mem_filter, mem_univ, true_and, ← hr]; grind
    rw [twoRhoOn_def, twoRhoOn_def, hL, hR,
      card_union_of_disjoint (disjoint_left.mpr fun c h1 h2 ↦ by simp_all [B]; omega),
      card_union_of_disjoint (disjoint_left.mpr fun c h1 h2 ↦ by simp_all [B']; omega)]
    push_cast; ring
  have htop := hrho (fun _ _ ↦ True) (fun _ ↦ Iff.rfl)
  have hcomp := hrho (fun x y ↦ s x = s y) (fun _ ↦ by simp [hs])
  have hle1 := card_filter_le B (s a = s ·); have hle2 := card_filter_le B' (s a = s ·)
  obtain ⟨_, _⟩ := hpar a b; simp only [filter_true] at htop
  simp only [lowestKType_def, paramAddRho_def]; omega

end TauCeti
