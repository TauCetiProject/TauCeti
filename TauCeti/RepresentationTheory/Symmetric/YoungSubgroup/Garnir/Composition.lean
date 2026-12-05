/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Garnir.Composition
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
composition (`YoungDiagram.exists_sizeUpTo_rowGarnirComposition_eq`) with the starts of the rows
and the two ends of the belt. This lets the merged
symmetrizer be placed in the two-sided ideal labelled by the sorted Garnir shape.

## References

* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), proof of Lemma 3.12.
-/

public section

namespace YoungDiagram

open TauCeti

/-- Two adjacent strands in a common block of the row Garnir composition lie in the merged
Garnir parabolic set: either both lie in the belt, or both lie in one row piece outside it. -/
theorem levelParabolicSet_rowGarnirComposition_index_subset {μ : YoungDiagram} {i j : ℕ}
    (hc : (i + 1, j) ∈ μ) :
    levelParabolicSet (μ.rowGarnirComposition i j hc).index ⊆
      rowGarnirMergedParabolicSet μ i j := by
  intro k hk
  have hj' : j < μ.rowLen i := mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.le_succ i) le_rfl hc)
  -- No partial sum of the composition is `k + 1`; its partial sums include every row start
  -- other than that of row `i + 1`, and both ends of the belt.
  have hne := (Composition.mem_levelParabolicSet_index_iff _ k).mp hk
  obtain ⟨ha, ⟨mb, hb⟩, ⟨mc, hc'⟩, hd⟩ := exists_sizeUpTo_rowGarnirComposition_eq hc
  have hbi := hb ▸ hne mb
  have hci := hc' ▸ hne mc
  -- The reading index of `(r, j)` is the start of row `r` plus `j`.
  have hread (r : ℕ) : μ.readingIndex (r, j) = (μ.rowLens.take r).sum + j := by
    rw [readingIndex_def, sum_take_rowLens_eq_card_filter_fst, sum_range_rowLen_eq_card_filter_fst]
  have h₁ := List.sum_take_succ μ.rowLens i (by
    rw [length_rowLens]
    exact rowLen_pos_iff.mp (by omega))
  simp only [get_rowLens] at h₁
  rw [mem_rowGarnirMergedParabolicSet, TauCeti.mem_rowGarnirParabolicSet,
    TauCeti.mem_youngParabolicSet_iff_forall_ne, TauCeti.shapePartition_parts_sort, hread, hread]
  by_cases hbelt : (μ.rowLens.take i).sum + j ≤ k ∧ k + 1 ≤ (μ.rowLens.take (i + 1)).sum + j
  · exact Or.inl hbelt
  -- Outside the belt, `k + 1` is not a row start: the start of row `i + 1` lies inside the belt.
  refine Or.inr ⟨fun m => ?_, by omega⟩
  rcases lt_trichotomy m (i + 1) with hm | rfl | hm
  · obtain ⟨m', hm'⟩ := ha m (by omega)
    exact hm' ▸ hne m'
  · omega
  · obtain ⟨p, rfl⟩ : ∃ p, m = i + 2 + p := ⟨m - (i + 2), by omega⟩
    obtain ⟨m', hm'⟩ := hd p
    exact hm' ▸ hne m'

end YoungDiagram
