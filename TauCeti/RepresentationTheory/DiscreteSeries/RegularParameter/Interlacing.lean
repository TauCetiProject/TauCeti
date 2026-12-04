/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.RegularParameter.Position
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Interlacing of doubled Harish-Chandra parameters and horizontal-strip branching

If two doubled Harish-Chandra parameters `l` (rank `n`, weight `(κ₀, e₀)`) and `l'` (rank `n + 1`,
weight `(κ, e)`) have interlacing upper tail counts (`#{i | x < l i} ≤ #{j | x < l' j} ≤
#{i | x < l i} + 1` for all `x : ℤ`), then their column highest weights interlace
(`TauCeti.columnHighestWeight_mem_Icc_of_card_filter_lt`), yielding monotonicity of `boxesBelow`
(`TauCeti.boxesBelow_le_of_columnHighestWeight_mem_Icc`) and horizontal-strip branching `κ = γ + κ₁`
with `κ₀ q = κ₁ q + γ (q + 1)` and `e₀ = e + κ₁ n`
(`TauCeti.exists_add_eq_of_columnHighestWeight_mem_Icc`).

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), `grh/src/New/Determinant/AuxiliaryForms/LastPath.lean`
(`section Interlacing`: `diagramWeight_eq_add_succ`, `diagramWeight_eq_zero_of_le_succ`,
`add_diagramWeight_mem_Icc_of_interlace`, `boxes_le_boxes_of_interlace`,
`exists_add_eq_of_interlace`), generalized to single-place `TauCeti.columnHighestWeight` and
`TauCeti.IsDoubledHCParameter` over arbitrary finite index types `ι`, `ι'`, dropping the place
index `Φ` and `DecidableEq` hypotheses, and covering `n = 0` in `boxesBelow` monotonicity.
-/

public section

open Finset

namespace TauCeti

/-- Row `q` of `columnHighestWeight n κ e` exceeds row `q + 1` by `κ (q + 1)` for `q + 1 < n`. -/
theorem columnHighestWeight_eq_columnHighestWeight_succ_add {n q : ℕ} (hq : q + 1 < n)
    (κ : ℕ → ℕ) (e : ℤ) :
    columnHighestWeight n κ e q = columnHighestWeight n κ e (q + 1) + κ (q + 1) := by
  have hIoo : Ioo q n = insert (q + 1) (Ioo (q + 1) n) := by
    ext h; simp only [mem_Ioo, mem_insert]; omega
  rw [columnHighestWeight_def, columnHighestWeight_def, hIoo, sum_insert (by simp)]
  omega

/-- Whenever `n ≤ q + 1`, `Ioo q n` is empty and `columnHighestWeight n κ e q = e`. -/
theorem columnHighestWeight_eq_of_le_succ {n q : ℕ} (hq : n ≤ q + 1) (κ : ℕ → ℕ) (e : ℤ) :
    columnHighestWeight n κ e q = e := by
  have hIoo : Ioo q n = ∅ := eq_empty_of_forall_notMem (by simp; omega)
  rw [columnHighestWeight_def, hIoo, sum_empty, add_zero]

/-- Interlacing of upper tail counts of doubled Harish-Chandra parameters `l` (rank `card ι`) and
`l'` (rank `card ι + 1`) implies interlacing of their column highest weights. -/
theorem columnHighestWeight_mem_Icc_of_card_filter_lt {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {κ κ₀ : ℕ → ℕ} {e e₀ : ℤ} {l : ι → ℤ} {l' : ι' → ℤ} (hn : Fintype.card ι' = Fintype.card ι + 1)
    (hl' : IsDoubledHCParameter κ e l') (hl : IsDoubledHCParameter κ₀ e₀ l)
    (h_interlace : ∀ x : ℤ,
      #{i : ι | x < l i} ≤ #{j : ι' | x < l' j} ∧ #{j : ι' | x < l' j} ≤ #{i : ι | x < l i} + 1)
    {q : ℕ} (hq : q < Fintype.card ι) :
    columnHighestWeight (Fintype.card ι) κ₀ e₀ q ∈
      Set.Icc (columnHighestWeight (Fintype.card ι') κ e (q + 1))
        (columnHighestWeight (Fintype.card ι') κ e q) := by
  obtain ⟨i, hi_val⟩ := hl.exists_eq hq
  obtain ⟨j, hj_val⟩ := hl'.exists_eq (p := q) (by omega)
  obtain ⟨j', hj'_val⟩ := hl'.exists_eq (p := q + 1) (by omega)
  have hi_pos : #{k : ι | l i < l k} = q := hl.card_filter_lt_eq i hi_val
  have hj_pos : #{k : ι' | l' j < l' k} = q := hl'.card_filter_lt_eq j hj_val
  have hj'_pos : #{k : ι' | l' j' < l' k} = q + 1 := hl'.card_filter_lt_eq j' hj'_val
  have h_upper : l i ≤ l' j := by
    by_contra! h_lt
    have h_many : q < #{k : ι | l' j < l k} := hi_pos ▸ card_lt_card (ssubset_iff_of_subset
      (fun k hk ↦ by simp only [mem_filter, mem_univ, true_and] at hk ⊢; exact h_lt.trans hk)
      |>.mpr ⟨i, by simp [h_lt], by simp⟩)
    have h_bound := (h_interlace (l' j)).1
    rw [hj_pos] at h_bound; omega
  have h_lower : l' j' ≤ l i := by
    by_contra! h_lt
    have h_many : q + 1 < #{k : ι' | l i < l' k} := hj'_pos ▸ card_lt_card (ssubset_iff_of_subset
      (fun k hk ↦ by simp only [mem_filter, mem_univ, true_and] at hk ⊢; exact h_lt.trans hk)
      |>.mpr ⟨j', by simp [h_lt], by simp⟩)
    have h_bound := (h_interlace (l i)).2
    rw [hi_pos] at h_bound; omega
  rw [hi_val, hj_val, doubledHCParameter_def, doubledHCParameter_def] at h_upper
  rw [hi_val, hj'_val, doubledHCParameter_def, doubledHCParameter_def] at h_lower
  rw [Set.mem_Icc]
  omega

/-- Interlacing of column highest weights in ranks `n` and `n + 1` implies
`boxesBelow n κ₀ ≤ boxesBelow (n + 1) κ`. -/
theorem boxesBelow_le_of_columnHighestWeight_mem_Icc {n : ℕ} {κ κ₀ : ℕ → ℕ} {e e₀ : ℤ}
    (h_interlace : ∀ q < n, columnHighestWeight n κ₀ e₀ q ∈
      Set.Icc (columnHighestWeight (n + 1) κ e (q + 1)) (columnHighestWeight (n + 1) κ e q)) :
    boxesBelow n κ₀ ≤ boxesBelow (n + 1) κ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [boxesBelow_def]
  have h_exp : e ≤ e₀ := by
    have hlast := (h_interlace (n - 1) (by omega)).1
    rwa [columnHighestWeight_eq_of_le_succ (by omega),
      columnHighestWeight_eq_of_le_succ (by omega)] at hlast
  rw [boxesBelow_eq_sum_sum_Ioo, boxesBelow_eq_sum_sum_Ioo, sum_range_succ]
  refine (sum_le_sum fun q hq ↦ ?_).trans (Nat.le_add_right _ _)
  have h_row := (h_interlace q (mem_range.mp hq)).2
  rw [columnHighestWeight_def, columnHighestWeight_def] at h_row
  have h_cast : ((∑ h ∈ Ioo q n, κ₀ h : ℕ) : ℤ) ≤ (∑ h ∈ Ioo q (n + 1), κ h : ℕ) := by
    rw [Nat.cast_sum, Nat.cast_sum]; omega
  exact_mod_cast h_cast

/-- Interlacing of column highest weights in ranks `n > 0` and `n + 1` yields a horizontal-strip
decomposition `γ + κ₁ = κ` with `κ₀ q = κ₁ q + γ (q + 1)` (`0 < q < n`) and `e₀ = e + κ₁ n`. -/
theorem exists_add_eq_of_columnHighestWeight_mem_Icc {n : ℕ} (hn : 0 < n) {κ κ₀ : ℕ → ℕ}
    {e e₀ : ℤ}
    (h_interlace : ∀ q < n, columnHighestWeight n κ₀ e₀ q ∈
      Set.Icc (columnHighestWeight (n + 1) κ e (q + 1)) (columnHighestWeight (n + 1) κ e q)) :
    ∃ γ κ₁ : ℕ → ℕ, γ + κ₁ = κ ∧
      (∀ q ∈ Ioo 0 n, κ₀ q = κ₁ q + γ (q + 1)) ∧ e₀ = e + κ₁ n := by
  let d (q : ℕ) : ℤ := columnHighestWeight n κ₀ e₀ q - columnHighestWeight (n + 1) κ e (q + 1)
  have hd (q : ℕ) (hq : q < n) : 0 ≤ d q ∧ d q ≤ κ (q + 1) := by
    have hq' := h_interlace q hq
    rw [Set.mem_Icc,
      columnHighestWeight_eq_columnHighestWeight_succ_add (n := n + 1) (q := q) (by omega)] at hq'
    dsimp only [d]; omega
  let γ (q : ℕ) : ℕ := κ q - (d (q - 1)).toNat
  let κ₁ (q : ℕ) : ℕ := min (κ q) (d (q - 1)).toNat
  refine ⟨γ, κ₁, funext fun q ↦ Nat.sub_add_min_cancel (κ q) _, fun q hq ↦ ?_, ?_⟩
  · rcases q with _ | q
    · simp at hq
    have hq_lt : q + 1 < n := (mem_Ioo.mp hq).2
    have h_diff : d q - d (q + 1) = (κ₀ (q + 1) : ℤ) - κ (q + 1 + 1) := by
      dsimp only [d]
      rw [columnHighestWeight_eq_columnHighestWeight_succ_add (n := n) (q := q) hq_lt,
        columnHighestWeight_eq_columnHighestWeight_succ_add (n := n + 1) (q := q + 1) (by omega)]
      omega
    have h0 := hd q (by omega)
    have h1 := hd (q + 1) hq_lt
    have hto0 : ((d q).toNat : ℤ) = d q := Int.toNat_of_nonneg h0.1
    have hto1 : ((d (q + 1)).toNat : ℤ) = d (q + 1) := Int.toNat_of_nonneg h1.1
    simp only [γ, κ₁, add_tsub_cancel_right]
    omega
  · have h_diff : d (n - 1) = e₀ - e := by
      dsimp only [d]
      rw [columnHighestWeight_eq_of_le_succ (by omega),
        columnHighestWeight_eq_of_le_succ (by omega)]
    have hlast := hd (n - 1) (by omega)
    rw [Nat.sub_add_cancel hn] at hlast
    have hto : ((d (n - 1)).toNat : ℤ) = d (n - 1) := Int.toNat_of_nonneg hlast.1
    dsimp only [κ₁]
    omega

end TauCeti
