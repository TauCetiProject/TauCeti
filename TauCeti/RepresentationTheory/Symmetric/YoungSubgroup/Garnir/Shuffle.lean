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

Conjugating a belt permutation by the Young conjugator of `t` fixes every label outside the
belt of `t`, and the Young conjugator factors as `r₀ y⁻¹` with `y` a minimal row shuffle and
`r₀` minimal for the belt parabolic subgroup. The second factorization is the one along which
the Hecke Garnir relation straightens a Dipper–James vector.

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

private theorem rowYoungConjugator_conj_inv_smul (t : RowStandardTableau μ)
    (w : Equiv.Perm (Fin μ.card)) :
    (rowYoungConjugator t.toTableau * w⁻¹ * (rowYoungConjugator t.toTableau)⁻¹) • t =
      (rowYoungConjugator t.toTableau * w⁻¹) • rowSuperstandard μ := by
  calc
    _ = (rowYoungConjugator t.toTableau * w⁻¹ *
        (rowYoungConjugator t.toTableau)⁻¹) •
        (rowYoungConjugator t.toTableau • rowSuperstandard μ) :=
      congrArg _ t.rowYoungConjugator_smul_rowSuperstandard.symm
    _ = _ := by simp only [← mul_smul, inv_mul_cancel_right]

/-- Conjugating a permutation of the row-reading Garnir belt by the Young conjugator of `t` gives
a permutation fixing every label outside the Garnir belt of `t`. -/
theorem rowYoungConjugator_mul_mul_inv_apply_of_notMem (t : RowStandardTableau μ) {i j : ℕ}
    (hc : (i + 1, j) ∈ μ) {b : Equiv.Perm (Fin μ.card)}
    (hb : b ∈ (permCoxeterSystem μ.card).parabolic (rowGarnirParabolicSet μ i j))
    (k : Fin μ.card) (hk : k ∉ t.toTableau.rowGarnirBelt i j) :
    (rowYoungConjugator t.toTableau * b * (rowYoungConjugator t.toTableau)⁻¹) k = k := by
  have hmem : k ∈ t.toTableau.rowGarnirBelt i j ↔
      (rowYoungConjugator t.toTableau)⁻¹ k ∈
        (StandardYoungTableau.rowSuperstandard μ).toTableau.rowGarnirBelt i j := by
    conv_lhs => rw [← relabel_rowYoungConjugator_rowSuperstandard t.toTableau]
    simp only [mem_rowGarnirBelt, rowIndex_relabel, colIndex_relabel]
  have hfix := (mem_parabolic_rowGarnirParabolicSet_iff hc b).mp hb
    ((rowYoungConjugator t.toTableau)⁻¹ k) (fun h => hk (hmem.mpr h))
  simp only [Equiv.Perm.mul_apply]
  rw [hfix]
  exact (rowYoungConjugator t.toTableau).apply_symm_apply k

/-- The Young conjugator of `t` factors through a minimal row shuffle of any row-reading Garnir
belt: `d(t) = r₀ y⁻¹`, where `y` is a belt permutation with no left row descent and `r₀ = d(t) y`
is minimal in its coset of the belt parabolic subgroup. No column inversion is needed. -/
theorem exists_garnir_shuffle_isMinimalCosetRep_mul (t : RowStandardTableau μ) (i j : ℕ) :
    ∃ y ∈ (permCoxeterSystem μ.card).parabolic (rowGarnirParabolicSet μ i j),
      (∀ k ∈ youngParabolicSet (shapePartition μ),
        ¬ (permCoxeterSystem μ.card).IsLeftDescent y k) ∧
      (permCoxeterSystem μ.card).IsMinimalCosetRep (rowGarnirParabolicSet μ i j)
        (rowYoungConjugator t.toTableau * y) := by
  let cs := permCoxeterSystem μ.card
  obtain ⟨y, hyB, hmin⟩ := cs.exists_isMinimalCosetRep (rowGarnirParabolicSet μ i j)
    (rowYoungConjugator t.toTableau)
  refine ⟨y, hyB, fun k hk hdesc => ?_, hmin⟩
  -- A row descent `k` of `y` would be a right descent of `d(t) = r₀ y⁻¹` in the row parabolic.
  have hkB := cs.simple_mem_parabolic_of_isLeftDescent hyB hdesc
  have h₁ := cs.length_mul_of_isMinimalCosetRep hmin (inv_mem hyB)
  have h₂ := cs.length_mul_of_isMinimalCosetRep hmin (mul_mem (inv_mem hyB) hkB)
  have h₃ := cs.isRightDescent_inv_iff.mpr hdesc
  rw [cs.isRightDescent_iff] at h₃
  rw [mul_inv_cancel_right] at h₁
  rw [← mul_assoc, mul_inv_cancel_right] at h₂
  refine (cs.isMinimalCosetRep_iff.mp t.isMinimalCosetRep_rowYoungConjugator) k hk ?_
  rw [cs.isRightDescent_iff]
  omega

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
  rw [← t.rowYoungConjugator_conj_inv_smul]
  exact t.toLex_rowIndex_smul_lt hc hinv
    (t.rowYoungConjugator_mul_mul_inv_apply_of_notMem hc (inv_mem hwb))
    (fun h => hw ((t.rowYoungConjugator_smul_inv_eq_self_iff hwr).mp
      ((t.rowYoungConjugator_conj_inv_smul w).symm.trans h)))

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
  refine garnir_induction hstd (fun t i j hc hinv ih => ?_) t
  refine hstep t i j hc hinv fun w hw hne => ?_
  rw [← t.rowYoungConjugator_conj_inv_smul]
  exact ih _ (t.rowYoungConjugator_mul_mul_inv_apply_of_notMem hc (inv_mem w.property))
    (fun h => hne ((t.rowYoungConjugator_smul_inv_eq_self_iff hw).mp
      ((t.rowYoungConjugator_conj_inv_smul w).symm.trans h)))

end TauCeti.RowStandardTableau
