/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.StandardTableau.Order
public import TauCeti.RepresentationTheory.Symmetric.YoungSubgroup.RowStandardTableau

/-!
# Distinguished row-column matchings

The permutation carrying the row-reading tableau to the column-reading tableau is the
unique collision-free matching that is increasing on each source row and whose inverse is
increasing on each target column. These are precisely the two minimal-parabolic-coset
conditions. Identifying this distinguished representative is the equal-shape combinatorial
step in the row-symmetrizer/column-antisymmetrizer sandwich calculation for Hecke algebras.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, Section 3.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3.
-/

public section

namespace TauCeti

open YoungTableau StandardYoungTableau

variable {μ : YoungDiagram}

private theorem rowIndex_inv_colSuperstandard
    {d : Equiv.Perm (Fin μ.card)}
    (hc : (permCoxeterSystem μ.card).IsMinimalCosetRep
      (levelParabolicSet (colIndex (colSuperstandard μ).toTableau)) d⁻¹)
    (hmatch : ∀ k, colIndex (colSuperstandard μ).toTableau (d k) =
      colIndex (rowSuperstandard μ).toTableau k) (k : Fin μ.card) :
    rowIndex (rowSuperstandard μ).toTableau (d⁻¹ k) =
      rowIndex (colSuperstandard μ).toTableau k := by
  let r := rowSuperstandard μ
  let c := colSuperstandard μ
  have hc' := (isMinimalCosetRep_levelParabolicSet_iff
    monotone_colIndex_colSuperstandard).mp hc
  let s : RowStandardTableau μ.transpose :=
    { toTableau := YoungTableau.transpose (relabel d⁻¹ c.toTableau)
      row_strict' := fun h hmem => by
        simp only [YoungTableau.transpose_apply, YoungDiagram.transposeCellsEquiv_apply,
          relabel_apply, Fin.cast_lt_cast]
        exact hc' (c.col_strict h (YoungDiagram.mem_transpose.mp hmem))
          (by simp only [c, colIndex_apply, Prod.swap]) }
  have ht : Monotone (colIndex (YoungTableau.transpose r.toTableau)) := by
    intro a b hab
    simpa only [colIndex_transpose, r, rowIndex_rowSuperstandard] using
      Fin.le_def.mp (youngBlock_mono (shapePartition μ) ((Fin.cast_le_cast _).mpr hab))
  have hs : Function.Injective fun k =>
      (rowIndex s.toTableau k, colIndex (YoungTableau.transpose r.toTableau) k) := by
    intro a b hab
    simp only [s, rowIndex_transpose, colIndex_relabel, inv_inv,
      colIndex_transpose] at hab
    have heq := rowIndex_colIndex_injective r.toTableau
      (Prod.ext (congrArg Prod.snd hab) (by
        simpa only [r, c, hmatch] using congrArg Prod.fst hab))
    exact Fin.cast_injective _ heq
  have h := congrFun (s.colIndex_eq_of_monotone_of_injective
    (YoungTableau.transpose r.toTableau) ht hs)
    (Fin.cast (YoungDiagram.card_transpose μ).symm (d⁻¹ k))
  simpa only [s, colIndex_transpose, rowIndex_relabel, inv_inv,
    Fin.cast_cast, Fin.cast_eq_self, Equiv.Perm.inv_def, Equiv.symm_apply_apply, r, c] using h

/-- Among representatives minimal on both prescribed sides, collision-freeness is equivalent
to being the row-reading-to-column-reading permutation. -/
theorem injective_rowIndex_colIndex_iff_eq_relabelPerm
    {d : Equiv.Perm (Fin μ.card)}
    (hr : (permCoxeterSystem μ.card).IsMinimalCosetRep
      (youngParabolicSet (shapePartition μ)) d)
    (hc : (permCoxeterSystem μ.card).IsMinimalCosetRep
      (levelParabolicSet (colIndex (colSuperstandard μ).toTableau)) d⁻¹) :
    Function.Injective (fun k => (rowIndex (rowSuperstandard μ).toTableau k,
      colIndex (colSuperstandard μ).toTableau (d k))) ↔
      d = relabelPerm (rowSuperstandard μ).toTableau (colSuperstandard μ).toTableau := by
  constructor
  · intro hinj
    let r := StandardYoungTableau.rowSuperstandard μ
    let c := StandardYoungTableau.colSuperstandard μ
    let s := RowStandardTableau.ofIsMinimalCosetRep hr
    have hs : Function.Injective fun k => (rowIndex s.toTableau k, colIndex c.toTableau k) := by
      intro a b hab
      apply d.symm.injective
      apply hinj
      simpa only [s, RowStandardTableau.toTableau_ofIsMinimalCosetRep, rowIndex_relabel,
        Equiv.Perm.inv_def, Equiv.apply_symm_apply] using hab
    have hcol := s.colIndex_eq_of_monotone_of_injective c.toTableau
      monotone_colIndex_colSuperstandard hs
    have hmatch (k : Fin μ.card) : colIndex c.toTableau (d k) = colIndex r.toTableau k := by
      have h := congrFun hcol (d k)
      simpa only [s, RowStandardTableau.toTableau_ofIsMinimalCosetRep, colIndex_relabel,
        Equiv.Perm.inv_def, Equiv.symm_apply_apply] using h
    apply Equiv.ext
    intro k
    apply rowIndex_colIndex_injective c.toTableau
    have hrow := rowIndex_inv_colSuperstandard hc hmatch (d k)
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hrow
    have heq : (rowIndex c.toTableau (d k), colIndex c.toTableau (d k)) =
        (rowIndex r.toTableau k, colIndex r.toTableau k) :=
      Prod.ext hrow.symm (hmatch k)
    simpa only [relabelPerm_apply, r, c, rowIndex_apply, colIndex_apply,
      rowIndex_def, colIndex_def, Equiv.symm_apply_apply] using heq
  · rintro rfl a b hab
    apply rowIndex_colIndex_injective (rowSuperstandard μ).toTableau
    simpa only [relabelPerm_apply, colIndex_apply, colIndex_def,
      Equiv.symm_apply_apply] using hab

/-- There is exactly one collision-free matching of equal shapes minimal on the source-row
and target-column sides. It carries row reading to column reading. -/
theorem existsUnique_isMinimalCosetRep_row_column :
    ∃! d : Equiv.Perm (Fin μ.card),
      (permCoxeterSystem μ.card).IsMinimalCosetRep
        (youngParabolicSet (shapePartition μ)) d ∧
      (permCoxeterSystem μ.card).IsMinimalCosetRep
        (levelParabolicSet (colIndex (colSuperstandard μ).toTableau)) d⁻¹ ∧
      Function.Injective (fun k => (rowIndex (rowSuperstandard μ).toTableau k,
        colIndex (colSuperstandard μ).toTableau (d k))) := by
  let r := rowSuperstandard μ
  let c := colSuperstandard μ
  let w := relabelPerm r.toTableau c.toTableau
  have hr : (permCoxeterSystem μ.card).IsMinimalCosetRep
      (youngParabolicSet (shapePartition μ)) w := by
    refine (isMinimalCosetRep_youngParabolicSet_iff (shapePartition μ) w).mpr ?_
    intro a b he hab
    have he : rowIndex r.toTableau a = rowIndex r.toTableau b := by
      simpa only [r, rowIndex_rowSuperstandard] using congrArg Fin.val he
    apply c.lt_of_colIndex_lt
    · simpa only [w, relabelPerm_apply, rowIndex_apply, rowIndex_def,
        Equiv.symm_apply_apply] using he
    · simpa only [w, relabelPerm_apply, colIndex_apply, colIndex_def, Equiv.symm_apply_apply] using
        (r.lt_iff_colIndex_lt he).mp hab
  have hc : (permCoxeterSystem μ.card).IsMinimalCosetRep
      (levelParabolicSet (colIndex c.toTableau)) w⁻¹ := by
    refine (isMinimalCosetRep_levelParabolicSet_iff monotone_colIndex_colSuperstandard).mpr ?_
    intro a b hab he
    apply r.lt_of_rowIndex_lt
    · simpa only [w, relabelPerm_inv, relabelPerm_apply, colIndex_apply,
        colIndex_def, Equiv.symm_apply_apply] using he
    · simpa only [w, relabelPerm_inv, relabelPerm_apply, rowIndex_apply,
        rowIndex_def, Equiv.symm_apply_apply] using
        (c.lt_iff_rowIndex_lt he).mp hab
  refine ⟨w, ⟨hr, hc, ?_⟩, fun d hd => ?_⟩
  · exact (injective_rowIndex_colIndex_iff_eq_relabelPerm hr hc).mpr rfl
  · exact (injective_rowIndex_colIndex_iff_eq_relabelPerm hd.1 hd.2.1).mp hd.2.2

end TauCeti
