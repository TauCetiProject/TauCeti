/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Garnir.Basic
public import TauCeti.RepresentationTheory.Symmetric.YoungSubgroup.RowStandardTableau

/-!
# The row Garnir belt as a standard parabolic subgroup

In the row-reading tableau, the row Garnir belt at `(i, j)` is the interval from the label
of `(i, j)` to the label of `(i + 1, j)`. Consequently its full permutation group is a standard
parabolic subgroup of the symmetric group. Its intersection with the row subgroup consists
exactly of the internal belt permutations, those preserving the upper half of the belt.

These identifications connect the tableau belt with the parabolic coset sums in a Hecke
Garnir relation. In particular the internal group is the parabolic on the intersection of
the two generator sets, so its minimal coset representatives supply a transversal with no
repeated internal terms. No coefficient ring or Hecke parameter enters these identifications.

When `(i + 1, j) ∈ μ`, conjugating a belt permutation by the Young conjugator of a tableau `t`
gives a permutation fixing every label outside the Garnir belt of `t`
(`TauCeti.YoungTableau.rowYoungConjugator_conj_apply_eq_self_of_notMem_rowGarnirBelt`).

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, Section 3.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Sections 3.1–3.3.
-/

public section

namespace TauCeti

open BraidGroup YoungTableau

/-- The simple generators inside the row-reading Garnir belt. It is the interval of adjacent
transpositions between the labels of `(i, j)` and `(i + 1, j)`. -/
def rowGarnirParabolicSet (μ : YoungDiagram) (i j : ℕ) : Set (Fin (μ.card - 1)) :=
  {k | μ.readingIndex (i, j) ≤ (k : ℕ) ∧ (k : ℕ) + 1 ≤ μ.readingIndex (i + 1, j)}

/-- The numerical bounds defining the row Garnir generator interval. -/
@[simp]
theorem mem_rowGarnirParabolicSet {μ : YoungDiagram} {i j : ℕ}
    {k : Fin (μ.card - 1)} :
    k ∈ rowGarnirParabolicSet μ i j ↔
      μ.readingIndex (i, j) ≤ (k : ℕ) ∧ (k : ℕ) + 1 ≤ μ.readingIndex (i + 1, j) :=
  Iff.rfl

end TauCeti

namespace YoungDiagram

open TauCeti

/-- The Garnir belt merged into one block, together with the remaining pieces of the rows.
The adjacent transpositions crossing either boundary of the belt are omitted; every row
transposition supported entirely outside the belt is retained. -/
def rowGarnirMergedParabolicSet (μ : YoungDiagram) (i j : ℕ) : Set (Fin (μ.card - 1)) :=
  rowGarnirParabolicSet μ i j ∪
    {k | k ∈ youngParabolicSet (shapePartition μ) ∧
      ((k : ℕ) + 1 < μ.readingIndex (i, j) ∨ μ.readingIndex (i + 1, j) < k)}

/-- The merged generator set consists of belt generators and row generators whose two
strands both lie strictly outside the belt interval. -/
@[simp]
theorem mem_rowGarnirMergedParabolicSet {μ : YoungDiagram} {i j : ℕ}
    {k : Fin (μ.card - 1)} :
    k ∈ rowGarnirMergedParabolicSet μ i j ↔
      k ∈ rowGarnirParabolicSet μ i j ∨
        k ∈ youngParabolicSet (shapePartition μ) ∧
          ((k : ℕ) + 1 < μ.readingIndex (i, j) ∨ μ.readingIndex (i + 1, j) < k) :=
  Iff.rfl

end YoungDiagram

namespace TauCeti

open BraidGroup YoungTableau

/-- A generator is in the Garnir parabolic precisely when both of its strands are in the
row-reading belt. -/
theorem mem_rowGarnirParabolicSet_iff_strand_mem_rowGarnirBelt {μ : YoungDiagram} {i j : ℕ}
    (hc : (i + 1, j) ∈ μ) (k : Fin (μ.card - 1)) :
    k ∈ rowGarnirParabolicSet μ i j ↔
      strand k ∈ (StandardYoungTableau.rowSuperstandard μ).toTableau.rowGarnirBelt i j ∧
        strandSucc k ∈
          (StandardYoungTableau.rowSuperstandard μ).toTableau.rowGarnirBelt i j := by
  simp only [rowGarnirParabolicSet, Set.mem_ofPred_eq,
    mem_rowGarnirBelt_rowSuperstandard_iff hc, val_strand, val_strandSucc]
  omega

/-- Membership in the Garnir parabolic is exactly support in the row-reading belt. -/
theorem mem_parabolic_rowGarnirParabolicSet_iff {μ : YoungDiagram} {i j : ℕ}
    (hc : (i + 1, j) ∈ μ) (σ : Equiv.Perm (Fin μ.card)) :
    σ ∈ (permCoxeterSystem μ.card).parabolic (rowGarnirParabolicSet μ i j) ↔
      ∀ k ∉ (StandardYoungTableau.rowSuperstandard μ).toTableau.rowGarnirBelt i j, σ k = k := by
  rw [rowGarnirParabolicSet, mem_parabolic_interval_iff]
  simp only [mem_rowGarnirBelt_rowSuperstandard_iff hc, not_and_or, not_le]

/-- The internal Garnir parabolic consists exactly of belt permutations preserving the upper
half. This is the subgroup by which a Garnir shuffle takes its cosets. -/
theorem mem_parabolic_youngParabolicSet_inter_rowGarnirParabolicSet_iff
    {μ : YoungDiagram} {i j : ℕ} (hc : (i + 1, j) ∈ μ)
    (σ : Equiv.Perm (Fin μ.card)) :
    σ ∈ (permCoxeterSystem μ.card).parabolic
        (youngParabolicSet (shapePartition μ) ∩ rowGarnirParabolicSet μ i j) ↔
      (∀ k ∉ (StandardYoungTableau.rowSuperstandard μ).toTableau.rowGarnirBelt i j, σ k = k) ∧
        ((StandardYoungTableau.rowSuperstandard μ).toTableau.rowGarnirUpper i j).image σ =
          (StandardYoungTableau.rowSuperstandard μ).toTableau.rowGarnirUpper i j := by
  let f := intervalLevel (n := μ.card) (μ.readingIndex (i, j)) (μ.readingIndex (i + 1, j))
  have hf : Monotone f := monotone_intervalLevel _ _
  have hinterval : levelParabolicSet f = rowGarnirParabolicSet μ i j :=
    levelParabolicSet_intervalLevel _ _
  have hsets : levelParabolicSet (fun k => (youngBlock (shapePartition μ) k, f k)) =
      youngParabolicSet (shapePartition μ) ∩ rowGarnirParabolicSet μ i j := by
    ext k
    simp only [mem_levelParabolicSet, Prod.mk.injEq, Set.mem_inter_iff,
      mem_youngParabolicSet_iff, ← hinterval]
  have hgroups : (permCoxeterSystem μ.card).parabolic
        (youngParabolicSet (shapePartition μ) ∩ rowGarnirParabolicSet μ i j) =
      youngSubgroup (shapePartition μ) ⊓
        (permCoxeterSystem μ.card).parabolic (rowGarnirParabolicSet μ i j) := by
    rw [← hsets, parabolic_levelParabolicSet_eq_fiberSubgroup ((youngBlock_mono _).prodMk hf),
      ← fiberSubgroup_inf, ← youngSubgroup_eq_fiberSubgroup,
      ← parabolic_levelParabolicSet_eq_fiberSubgroup hf, hinterval]
  rw [hgroups, Subgroup.mem_inf, mem_parabolic_rowGarnirParabolicSet_iff hc]
  let t := RowStandardTableau.rowSuperstandard μ
  have hrow : σ ∈ youngSubgroup (shapePartition μ) ↔ σ • t = t := by
    rw [← (RowStandardTableau.tabloidEquiv μ).injective.eq_iff]
    rw [RowStandardTableau.tabloidEquiv_smul]
    simp only [RowStandardTableau.tabloidEquiv_apply, t,
      RowStandardTableau.rowSuperstandard_toTableau,
      smul_tabloid_eq_self_iff, rowSubgroup_rowSuperstandard]
  rw [hrow, and_comm]
  apply and_congr_right
  intro hfix
  have ht : t.toTableau = (StandardYoungTableau.rowSuperstandard μ).toTableau :=
    RowStandardTableau.rowSuperstandard_toTableau μ
  rw [← ht] at hfix ⊢
  exact t.smul_eq_self_iff_image_rowGarnirUpper_eq hfix

end TauCeti

namespace TauCeti.YoungTableau

variable {μ : YoungDiagram}

/-- If `(i + 1, j) ∈ μ`, conjugating a permutation of the row-reading Garnir belt at `(i, j)` by
the Young conjugator of `t` gives a permutation fixing every label outside the Garnir belt of
`t`. -/
theorem rowYoungConjugator_conj_apply_eq_self_of_notMem_rowGarnirBelt (t : YoungTableau μ)
    {i j : ℕ} (hc : (i + 1, j) ∈ μ) {b : Equiv.Perm (Fin μ.card)}
    (hb : b ∈ (permCoxeterSystem μ.card).parabolic (rowGarnirParabolicSet μ i j))
    (k : Fin μ.card) (hk : k ∉ t.rowGarnirBelt i j) :
    (rowYoungConjugator t * b * (rowYoungConjugator t)⁻¹) k = k := by
  have hmem : k ∈ t.rowGarnirBelt i j ↔
      (rowYoungConjugator t)⁻¹ k ∈
        (StandardYoungTableau.rowSuperstandard μ).toTableau.rowGarnirBelt i j := by
    conv_lhs => rw [← relabel_rowYoungConjugator_rowSuperstandard t]
    simp only [mem_rowGarnirBelt, rowIndex_relabel, colIndex_relabel]
  have hfix := (mem_parabolic_rowGarnirParabolicSet_iff hc b).mp hb
    ((rowYoungConjugator t)⁻¹ k) (fun h => hk (hmem.mpr h))
  simp only [Equiv.Perm.mul_apply]
  rw [hfix]
  exact (rowYoungConjugator t).apply_symm_apply k

end TauCeti.YoungTableau
