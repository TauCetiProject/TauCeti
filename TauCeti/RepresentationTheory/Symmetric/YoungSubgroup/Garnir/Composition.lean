/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Garnir.Composition
public import TauCeti.Data.List.TakeDrop
public import TauCeti.RepresentationTheory.Symmetric.YoungSubgroup.Composition
public import TauCeti.RepresentationTheory.Symmetric.YoungSubgroup.Garnir.Basic

/-!
# The row Garnir composition and the merged Garnir parabolic

At a cell `(i + 1, j)` of a Young diagram `μ`, the integral Garnir relation lands in the left
ideal of the symmetrizer of `YoungDiagram.rowGarnirMergedParabolicSet μ i j`, the row-reading
Garnir belt merged into one block together with the remaining row pieces. The composition
`YoungDiagram.rowGarnirComposition μ i j` records the sizes of those consecutive blocks; its
sorted shape is lexicographically larger than `μ`.

This file proves that the parabolic set of that composition is contained in the merged Garnir
parabolic set: two adjacent strands in a common block of the composition are either both in
the belt or both in one row piece outside it. The proof compares the partial sums of the
composition with the starts of the rows and the two ends of the belt. This lets the merged
symmetrizer be placed in the two-sided ideal labelled by the sorted Garnir shape.

## References

* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), proof of Lemma 3.12.
-/

public section

namespace YoungDiagram

open TauCeti

/-- The partial sums of the row Garnir blocks, before the empty pieces are removed: the starts of
the rows other than row `i + 1`, and the two ends of the belt. -/
private theorem sum_take_rowGarnirBlocks_unfiltered {μ : YoungDiagram} {i j : ℕ}
    (hc : (i + 1, j) ∈ μ) {L : List ℕ}
    (hL : L = μ.rowLens.take i ++ [j, μ.rowLen i + 1, μ.rowLen (i + 1) - (j + 1)] ++
      μ.rowLens.drop (i + 2)) :
    (∀ m ≤ i, (L.take m).sum = (μ.rowLens.take m).sum) ∧
      (L.take (i + 1)).sum = (μ.rowLens.take i).sum + j ∧
      (L.take (i + 2)).sum = (μ.rowLens.take i).sum + j + μ.rowLen i + 1 ∧
      ∀ p, (L.take (i + 3 + p)).sum = (μ.rowLens.take (i + 2 + p)).sum := by
  subst hL
  have hj := mem_iff_lt_rowLen.mp hc
  have hi : i + 1 < μ.rowLens.length := by
    rw [length_rowLens]
    exact rowLen_pos_iff.mp (by omega)
  have hlen : (μ.rowLens.take i).length = i := List.length_take_of_le (by omega)
  have hA (m : ℕ) (hm : i ≤ m) : (μ.rowLens.take i).take m = μ.rowLens.take i :=
    List.take_of_length_le (by omega)
  have h₁ := List.sum_take_succ μ.rowLens i (by omega)
  have h₂ : (μ.rowLens.take (i + 2)).sum = (μ.rowLens.take (i + 1)).sum + μ.rowLen (i + 1) := by
    simpa only [get_rowLens] using List.sum_take_succ μ.rowLens (i + 1) hi
  simp only [get_rowLens] at h₁
  refine ⟨fun m hm => ?_, ?_, ?_, fun p => ?_⟩
  · rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_take,
      min_eq_left hm]
  · rw [List.append_assoc, List.take_append, hlen, hA _ (by omega), Nat.add_sub_cancel_left]
    simp
  · rw [List.append_assoc, List.take_append, hlen, hA _ (by omega), Nat.add_sub_cancel_left]
    simp
    omega
  · rw [List.append_assoc, List.take_append, hlen, hA _ (by omega),
      show i + 3 + p - i = p + 1 + 1 + 1 by omega,
      List.take_add (l := μ.rowLens) (i := i + 2) (j := p)]
    simp only [List.cons_append, List.nil_append, List.take_succ_cons, List.sum_append,
      List.sum_cons]
    omega

/-- Two adjacent strands in a common block of the row Garnir composition lie in the merged
Garnir parabolic set: either both lie in the belt, or both lie in one row piece outside it. -/
theorem levelParabolicSet_rowGarnirComposition_index_subset {μ : YoungDiagram} {i j : ℕ}
    (hc : (i + 1, j) ∈ μ) :
    levelParabolicSet (μ.rowGarnirComposition i j hc).index ⊆
      rowGarnirMergedParabolicSet μ i j := by
  intro k hk
  have hj' : j < μ.rowLen i := mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.le_succ i) le_rfl hc)
  set L := μ.rowLens.take i ++ [j, μ.rowLen i + 1, μ.rowLen (i + 1) - (j + 1)] ++
    μ.rowLens.drop (i + 2) with hL
  -- Removing the empty pieces keeps the partial sums, so no partial sum of `L` is `k + 1`.
  have hne (m : ℕ) : (L.take m).sum ≠ k + 1 := by
    obtain ⟨m', hm'⟩ := List.exists_sum_take_filter_ne_zero_eq L m
    have h := (Composition.mem_levelParabolicSet_index_iff _ k).mp hk m'
    rwa [Composition.sizeUpTo, rowGarnirComposition_blocks, rowGarnirBlocks_def, hm'] at h
  obtain ⟨ha, hb, hc', hd⟩ := sum_take_rowGarnirBlocks_unfiltered hc hL
  have hR (m : ℕ) : (μ.rowLens.take m).sum = ∑ r ∈ Finset.range m, μ.rowLen r := by
    rw [sum_take_rowLens_eq_card_filter_fst, sum_range_rowLen_eq_card_filter_fst]
  have h₁ := List.sum_take_succ μ.rowLens i (by
    rw [length_rowLens]
    exact rowLen_pos_iff.mp (by omega))
  simp only [get_rowLens] at h₁
  rw [mem_rowGarnirMergedParabolicSet, TauCeti.mem_rowGarnirParabolicSet,
    TauCeti.mem_youngParabolicSet_iff_forall_ne, TauCeti.shapePartition_parts_sort,
    readingIndex_def, readingIndex_def]
  dsimp only
  rw [← hR, ← hR]
  have hbi := hne (i + 1)
  have hci := hne (i + 2)
  rw [hb] at hbi
  rw [hc'] at hci
  by_cases hbelt : (μ.rowLens.take i).sum + j ≤ k ∧ k + 1 ≤ (μ.rowLens.take (i + 1)).sum + j
  · exact Or.inl hbelt
  -- Outside the belt, `k + 1` is not a row start: the start of row `i + 1` lies inside the belt.
  refine Or.inr ⟨fun m => ?_, by omega⟩
  rcases lt_trichotomy m (i + 1) with hm | rfl | hm
  · rw [← ha m (by omega)]
    exact hne m
  · omega
  · obtain ⟨p, rfl⟩ : ∃ p, m = i + 2 + p := ⟨m - (i + 2), by omega⟩
    rw [← hd p]
    exact hne _

end YoungDiagram
