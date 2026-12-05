/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.YoungSubgroup.Garnir.Basic
public import TauCeti.GroupTheory.Perm.WeakOrder

/-!
# Length cancellation along Garnir shuffles

At a column inversion in a row-standard tableau, every entry in the upper part of the
Garnir belt exceeds every entry in the lower part. The tableau conjugator therefore
reverses every inversion of the inverse of a minimal row shuffle in that belt. Multiplying
by the shuffle cancels exactly its length. This identifies a reduced factorization of the
tableau conjugator, which gives an integral PBW factorization in the Hecke algebra.

## References

* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), proof of Lemma 3.12.
-/

public section

namespace TauCeti

open YoungTableau

private theorem mem_rowGarnirBelt_of_inv_lt {μ : YoungDiagram} {i j : ℕ}
    (hc : (i + 1, j) ∈ μ) {v : Equiv.Perm (Fin μ.card)}
    (hv : v ∈ (permCoxeterSystem μ.card).parabolic (rowGarnirParabolicSet μ i j))
    {a b : Fin μ.card} (hab : a < b) (hinv : v⁻¹ b < v⁻¹ a) :
    a ∈ (StandardYoungTableau.rowSuperstandard μ).toTableau.rowGarnirBelt i j ∧
      b ∈ (StandardYoungTableau.rowSuperstandard μ).toTableau.rowGarnirBelt i j := by
  let f := intervalLevel (n := μ.card) (μ.readingIndex (i, j))
    (μ.readingIndex (i + 1, j))
  have hm : v⁻¹ ∈ fiberSubgroup f := by
    apply parabolic_levelParabolicSet_le_fiberSubgroup f
    have hs : levelParabolicSet f = rowGarnirParabolicSet μ i j := by
      ext k
      simp only [f, levelParabolicSet_intervalLevel, mem_rowGarnirParabolicSet,
        Set.mem_ofPred_eq]
    rw [hs]
    exact inv_mem hv
  have ha := mem_fiberSubgroup.mp hm a
  have hb := mem_fiberSubgroup.mp hm b
  have hle := monotone_intervalLevel (μ.readingIndex (i, j))
    (μ.readingIndex (i + 1, j)) hinv.le
  dsimp only [f] at ha hb
  rw [hb, ha] at hle
  simp only [intervalLevel_def] at hle
  rw [mem_rowGarnirBelt_rowSuperstandard_iff hc,
    mem_rowGarnirBelt_rowSuperstandard_iff hc]
  have := Fin.lt_def.mp hab
  omega

namespace RowStandardTableau

variable {μ : YoungDiagram}

/-- At a column inversion, the inverse inversions of a minimal row shuffle supported in the
row-reading Garnir belt are inversions of the tableau conjugator. -/
theorem rowYoungConjugator_lt_of_garnir_shuffle (t : RowStandardTableau μ) {i j : ℕ}
    (hc : (i + 1, j) ∈ μ)
    (hinv : t ⟨(i + 1, j), hc⟩ < t ⟨(i, j), μ.up_left_mem (by omega) le_rfl hc⟩)
    {v : Equiv.Perm (Fin μ.card)}
    (hv : v ∈ (permCoxeterSystem μ.card).parabolic (rowGarnirParabolicSet μ i j))
    (hmin : ∀ k ∈ youngParabolicSet (shapePartition μ),
      ¬ (permCoxeterSystem μ.card).IsLeftDescent v k)
    {a b : Fin μ.card} (hab : a < b) (hvab : v⁻¹ b < v⁻¹ a) :
    rowYoungConjugator t.toTableau b < rowYoungConjugator t.toTableau a := by
  let r := (StandardYoungTableau.rowSuperstandard μ).toTableau
  have hrows (k : Fin μ.card) : rowIndex r k = youngBlock (shapePartition μ) k := by
    simpa only [r, rowYoungConjugator_rowSuperstandard, Equiv.Perm.one_apply] using
      rowIndex_rowYoungConjugator r k
  have hvm : (permCoxeterSystem μ.card).IsMinimalCosetRep
      (youngParabolicSet (shapePartition μ)) v⁻¹ :=
    (permCoxeterSystem μ.card).isMinimalCosetRep_iff.mpr fun k hk hd =>
      hmin k hk ((permCoxeterSystem μ.card).isRightDescent_inv_iff.mp hd)
  have hne : rowIndex r a ≠ rowIndex r b := by
    intro he
    rw [hrows, hrows] at he
    exact (isMinimalCosetRep_youngParabolicSet_iff _ _).mp hvm (Fin.ext he) hab |>.not_gt hvab
  obtain ⟨ha, hb⟩ := mem_rowGarnirBelt_of_inv_lt hc hv hab hvab
  have hmono := StandardYoungTableau.monotone_rowIndex_rowSuperstandard hab.le
  obtain ⟨har, _haj⟩ | ⟨har, _haj⟩ := mem_rowGarnirBelt.mp ha <;>
    obtain ⟨hbr, _hbj⟩ | ⟨hbr, _hbj⟩ := mem_rowGarnirBelt.mp hb
  all_goals try { exact (hne (har.trans hbr.symm)).elim }
  · apply t.lt_of_mem_rowGarnirBelt_sdiff_rowGarnirUpper hc hinv
    · apply mem_rowGarnirUpper.mpr
      rw [rowIndex_rowYoungConjugator, ← hrows, colIndex_rowYoungConjugator]
      exact ⟨har, _haj⟩
    · apply mem_rowGarnirBelt_sdiff_rowGarnirUpper.mpr
      apply mem_rowGarnirLower.mpr
      rw [rowIndex_rowYoungConjugator, ← hrows, colIndex_rowYoungConjugator]
      exact ⟨hbr, _hbj⟩
  · simp only [r] at hne
    omega

/-- A minimal row shuffle in an inverted Garnir belt cancels exactly its Coxeter length
from the tableau conjugator. The product need not itself be a row-standard conjugator. -/
theorem length_rowYoungConjugator_mul_garnir_shuffle (t : RowStandardTableau μ) {i j : ℕ}
    (hc : (i + 1, j) ∈ μ)
    (hinv : t ⟨(i + 1, j), hc⟩ < t ⟨(i, j), μ.up_left_mem (by omega) le_rfl hc⟩)
    {v : Equiv.Perm (Fin μ.card)}
    (hv : v ∈ (permCoxeterSystem μ.card).parabolic (rowGarnirParabolicSet μ i j))
    (hmin : ∀ k ∈ youngParabolicSet (shapePartition μ),
      ¬ (permCoxeterSystem μ.card).IsLeftDescent v k) :
    (permCoxeterSystem μ.card).length (rowYoungConjugator t.toTableau * v) +
        (permCoxeterSystem μ.card).length v =
      (permCoxeterSystem μ.card).length (rowYoungConjugator t.toTableau) := by
  exact Equiv.Perm.permCoxeterSystem_length_mul_add_length_of_inversions _ _
    fun _ _ hab hvab => t.rowYoungConjugator_lt_of_garnir_shuffle hc hinv hv hmin hab hvab

end RowStandardTableau

end TauCeti
