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
  have hrows (k : Fin μ.card) : rowIndex r k = youngBlock (shapePartition μ) k :=
    YoungTableau.rowIndex_rowSuperstandard μ k
  have hvm : (permCoxeterSystem μ.card).IsMinimalCosetRep
      (youngParabolicSet (shapePartition μ)) v⁻¹ :=
    (permCoxeterSystem μ.card).isMinimalCosetRep_iff.mpr fun k hk hd =>
      hmin k hk ((permCoxeterSystem μ.card).isRightDescent_inv_iff.mp hd)
  have hne : rowIndex r a ≠ rowIndex r b := by
    intro he
    rw [hrows, hrows] at he
    exact (isMinimalCosetRep_youngParabolicSet_iff _ _).mp hvm (Fin.ext he) hab |>.not_gt hvab
  have hv' : v⁻¹ ∈ (permCoxeterSystem μ.card).parabolic
      {k | μ.readingIndex (i, j) ≤ (k : ℕ) ∧ (k : ℕ) + 1 ≤ μ.readingIndex (i + 1, j)} := by
    simpa only [← mem_rowGarnirParabolicSet, Set.ofPred_mem_eq] using inv_mem hv
  have hbelts := mem_Icc_of_inversion_of_mem_parabolic_interval hv' hab hvab
  simp only [Set.mem_Icc] at hbelts
  rw [← mem_rowGarnirBelt_rowSuperstandard_iff hc,
    ← mem_rowGarnirBelt_rowSuperstandard_iff hc] at hbelts
  obtain ⟨ha, hb⟩ := hbelts
  have hmono : rowIndex r a ≤ rowIndex r b :=
    StandardYoungTableau.monotone_rowIndex_rowSuperstandard hab.le
  rcases mem_rowGarnirBelt.mp ha with ⟨har, haj⟩ | ⟨har, _⟩ <;>
    rcases mem_rowGarnirBelt.mp hb with ⟨hbr, hbj⟩ | ⟨hbr, hbj⟩
  · exact (hne (har.trans hbr.symm)).elim
  · apply t.lt_of_mem_rowGarnirBelt_sdiff_rowGarnirUpper hc hinv
    · apply mem_rowGarnirUpper.mpr
      rw [rowIndex_rowYoungConjugator, ← hrows, colIndex_rowYoungConjugator]
      exact ⟨har, haj⟩
    · apply mem_rowGarnirBelt_sdiff_rowGarnirUpper.mpr
      apply mem_rowGarnirLower.mpr
      rw [rowIndex_rowYoungConjugator, ← hrows, colIndex_rowYoungConjugator]
      exact ⟨hbr, hbj⟩
  · -- Reading order cannot place a lower-row label before an upper-row label.
    rw [har, hbr] at hmono
    omega
  · exact (hne (har.trans hbr.symm)).elim

/-- A minimal row shuffle in an inverted Garnir belt cancels exactly its Coxeter length
from the tableau conjugator. The product need not itself be a row-standard conjugator. -/
theorem length_rowYoungConjugator_mul_add_length_of_garnir_shuffle
    (t : RowStandardTableau μ) {i j : ℕ}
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
