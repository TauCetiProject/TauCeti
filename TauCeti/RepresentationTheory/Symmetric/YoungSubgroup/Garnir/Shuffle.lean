/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.YoungSubgroup.Garnir.Basic

/-!
# Descent along the parabolic Garnir shuffles

The parabolic Garnir sum uses the permutations in the row-reading belt having no left
row descent. Their inverses are minimal representatives for the row subgroup. Transporting
these shuffles to a row-standard tableau `t` by its Young conjugator gives distinct tableaux;
the identity gives `t`, and every other shuffle strictly decreases the row word at a column
inversion. Thus tableau straightening can induct on exactly the representatives appearing in
the algebraic shuffle sum, with no repeated internal belt permutations.

The inverse in the transport is essential: the algebraic sum uses representatives for right
cosets of the row subgroup, whereas the relabeling action on tableaux uses left cosets.

## References

* G. E. Murphy, *The representations of Hecke algebras of type A*, J. Algebra 173 (1995),
  97–121.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), proof of Lemma 3.12.
-/

public section

namespace TauCeti.RowStandardTableau

open YoungTableau StandardYoungTableau

variable {μ : YoungDiagram}

private theorem rowGarnir_conj_inv_fix (t : RowStandardTableau μ) {i j : ℕ}
    (hc : (i + 1, j) ∈ μ) {w : Equiv.Perm (Fin μ.card)}
    (hw : w ∈ (permCoxeterSystem μ.card).parabolic (rowGarnirParabolicSet μ i j))
    (k : Fin μ.card) (hk : k ∉ t.toTableau.rowGarnirBelt i j) :
    (rowYoungConjugator t.toTableau * w⁻¹ * (rowYoungConjugator t.toTableau)⁻¹) k = k := by
  have hmem : k ∈ t.toTableau.rowGarnirBelt i j ↔
      (rowYoungConjugator t.toTableau)⁻¹ k ∈
        (StandardYoungTableau.rowSuperstandard μ).toTableau.rowGarnirBelt i j := by
    conv_lhs => rw [← relabel_rowYoungConjugator_rowSuperstandard t.toTableau]
    simp only [mem_rowGarnirBelt, rowIndex_relabel, colIndex_relabel]
  have hfix := (mem_parabolic_rowGarnirParabolicSet_iff hc w⁻¹).mp (inv_mem hw)
    ((rowYoungConjugator t.toTableau)⁻¹ k) (fun h => hk (hmem.mpr h))
  simp only [Equiv.Perm.mul_apply]
  rw [hfix]
  exact (rowYoungConjugator t.toTableau).apply_symm_apply k

/-- Every nonidentity minimal shuffle of an inverted Garnir belt strictly decreases the row
word after transport to the tableau and row sorting. These are precisely the indices of the
parabolic Garnir sum. -/
theorem toLex_rowIndex_rowYoungConjugator_smul_inv_lt (t : RowStandardTableau μ)
    {i j : ℕ} (hc : (i + 1, j) ∈ μ)
    (hinv : t ⟨(i + 1, j), hc⟩ < t ⟨(i, j), μ.up_left_mem (by omega) le_rfl hc⟩)
    {w : Equiv.Perm (Fin μ.card)}
    (hwb : w ∈ (permCoxeterSystem μ.card).parabolic (rowGarnirParabolicSet μ i j))
    (hwr : ∀ k ∈ youngParabolicSet (shapePartition μ),
      ¬ (permCoxeterSystem μ.card).IsLeftDescent w k) (hw : w ≠ 1) :
    toLex (rowIndex ((rowYoungConjugator t.toTableau * w⁻¹) • rowSuperstandard μ).toTableau) <
      toLex (rowIndex t.toTableau) := by
  have ht : rowYoungConjugator t.toTableau • rowSuperstandard μ = t := by
    simp only [smul_def, rowSuperstandard_toTableau,
      relabel_rowYoungConjugator_rowSuperstandard, rowStandardize_toTableau]
  have htransport :
      (rowYoungConjugator t.toTableau * w⁻¹ * (rowYoungConjugator t.toTableau)⁻¹) • t =
        (rowYoungConjugator t.toTableau * w⁻¹) • rowSuperstandard μ := by
    calc
      _ = (rowYoungConjugator t.toTableau * w⁻¹ *
          (rowYoungConjugator t.toTableau)⁻¹) •
          (rowYoungConjugator t.toTableau • rowSuperstandard μ) := congrArg _ ht.symm
      _ = _ := by simp only [← mul_smul, inv_mul_cancel_right]
  rw [← htransport]
  exact t.toLex_rowIndex_smul_lt hc hinv (t.rowGarnir_conj_inv_fix hc hwb)
    (fun h => hw ((t.rowYoungConjugator_smul_inv_eq_self_iff hwr).mp
      (htransport.symm.trans h)))

/-- Row Garnir induction using only the minimal representatives that occur in the parabolic
shuffle sum. At a column inversion, only its nonidentity shuffles are needed. -/
theorem garnir_shuffle_induction {P : RowStandardTableau μ → Prop}
    (hstd : ∀ T : StandardYoungTableau μ, P T.toRowStandard)
    (hstep : ∀ (t : RowStandardTableau μ) (i j : ℕ) (hc : (i + 1, j) ∈ μ),
      t ⟨(i + 1, j), hc⟩ < t ⟨(i, j), μ.up_left_mem (by omega) le_rfl hc⟩ →
      (∀ w : (permCoxeterSystem μ.card).parabolic (rowGarnirParabolicSet μ i j),
        (∀ k ∈ youngParabolicSet (shapePartition μ),
          ¬ (permCoxeterSystem μ.card).IsLeftDescent (w : Equiv.Perm (Fin μ.card)) k) →
        (w : Equiv.Perm (Fin μ.card)) ≠ 1 →
        P ((rowYoungConjugator t.toTableau * (w : Equiv.Perm (Fin μ.card))⁻¹) •
          rowSuperstandard μ)) → P t)
    (t : RowStandardTableau μ) : P t := by
  let r (s t : RowStandardTableau μ) :=
    toLex (rowIndex s.toTableau) < toLex (rowIndex t.toTableau)
  have : IsTrans (RowStandardTableau μ) r := ⟨fun _ _ _ => lt_trans⟩
  have : Std.Irrefl r := ⟨fun _ => lt_irrefl _⟩
  induction t using (Finite.wellFounded_of_trans_of_irrefl r).induction with
  | h t ih =>
    by_cases ht : ∃ T : StandardYoungTableau μ, T.toRowStandard = t
    · obtain ⟨T, rfl⟩ := ht
      exact hstd T
    · obtain ⟨i, j, hc, hinv⟩ := t.exists_adjacent_col_inversion ht
      exact hstep t i j hc hinv fun w hw hne =>
        ih _ (t.toLex_rowIndex_rowYoungConjugator_smul_inv_lt hc hinv w.property hw hne)

end TauCeti.RowStandardTableau
