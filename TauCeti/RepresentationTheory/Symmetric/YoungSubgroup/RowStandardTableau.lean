/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.RowStandardTableau.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.Content
public import TauCeti.RepresentationTheory.Symmetric.Specht.Module
public import TauCeti.RepresentationTheory.Symmetric.YoungSubgroup.Parabolic

/-!
# Row-standard tableaux, minimal coset representatives, and tabloids

Every `μ`-tableau `t` determines its conjugator `TauCeti.YoungTableau.rowYoungConjugator t`, the
permutation of `Fin μ.card` carrying the consecutive-block labeling of `shapePartition μ` to `t`.
This file proves that:

1. `rowYoungConjugator` identifies row-standard `μ`-tableaux bijectively with the minimal
   left-coset representatives of `(permCoxeterSystem μ.card).parabolic
   (youngParabolicSet (shapePartition μ))` (`TauCeti.RowStandardTableau.minimalCosetRepEquiv`);
2. `YoungTableau.tabloid` identifies row-standard `μ`-tableaux
   `Equiv.Perm (Fin μ.card)`-equivariantly with the left cosets
   `Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ)`
   (`TauCeti.RowStandardTableau.tabloidEquiv`);
3. for a row-standard tableau `t` and a simple reflection `s_i`, `s_i * rowYoungConjugator t` is
   minimal in its left coset if and only if `i` and `i + 1` lie in distinct rows of `t`, and `i` is
   a left descent of `rowYoungConjugator t` if and only if `i + 1` lies in a strictly higher
   (smaller-numbered) row of `t` than `i`;
4. for a row-standard tableau `t`, the inverse conjugator carrying `t` to the row-superstandard
   tableau is minimal in its right coset
   (`TauCeti.RowStandardTableau.length_relabelPerm_rowSuperstandard_le_length_mul`).

Together with `TauCeti.TypeAHeckeAlgebra.permutationModuleBasis`, these equivalences and descent
criteria translate the parabolic Hecke basis and generator formulas directly into the combinatorial
row-standard-tableau basis of Dipper–James and Mathas.

## Main definitions

* `TauCeti.RowStandardTableau.ofIsMinimalCosetRep`: the row-standard tableau obtained by relabeling
  the row-superstandard tableau by a minimal left-coset representative.
* `TauCeti.RowStandardTableau.minimalCosetRepEquiv`: the equivalence between `RowStandardTableau μ`
  and minimal left-coset representatives of `youngParabolicSet (shapePartition μ)`.
* `TauCeti.RowStandardTableau.tabloidEquiv`: the `S_n`-equivariant equivalence between
  `RowStandardTableau μ` and `Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ)`.

## Main results

* `TauCeti.RowStandardTableau.rowYoungConjugator_smul`: `rowYoungConjugator` intertwines the
  `S_n`-action on `RowStandardTableau μ` with `CoxeterSystem.minimalCosetRep`.
* `TauCeti.RowStandardTableau.isMinimalCosetRep_transposition_mul_rowYoungConjugator_iff` and
  `TauCeti.RowStandardTableau.isLeftDescent_rowYoungConjugator_iff`: the combinatorial criteria for
  minimal left multiplication and left descents on row-standard tableaux.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, Section 3.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Lemma 3.3 and Lemma 3.4.
-/

public section

namespace TauCeti

open BraidGroup

namespace RowStandardTableau

variable {μ : YoungDiagram}

/-! ### Equivalence with minimal left-coset representatives -/

/-- The Young conjugator of a row-standard tableau is a minimal left-coset representative for
`youngParabolicSet (shapePartition μ)`. -/
theorem isMinimalCosetRep_rowYoungConjugator (t : RowStandardTableau μ) :
    (permCoxeterSystem μ.card).IsMinimalCosetRep
      (youngParabolicSet (shapePartition μ))
      (YoungTableau.rowYoungConjugator t.toTableau) := by
  rw [isMinimalCosetRep_youngParabolicSet_iff]
  intro a b hblk hab
  obtain ⟨⟨i, j₁⟩, rfl⟩ := (youngBlocksEquiv (shapePartition μ)).surjective a
  obtain ⟨⟨i', j₂⟩, rfl⟩ := (youngBlocksEquiv (shapePartition μ)).surjective b
  rw [youngBlock_youngBlocksEquiv, youngBlock_youngBlocksEquiv] at hblk
  dsimp only at hblk
  subst i'
  rcases (youngBlocksEquiv_lt_youngBlocksEquiv_iff (shapePartition μ)).mp hab with hlt | ⟨-, hj⟩
  · exact absurd hlt (lt_irrefl _)
  · rw [YoungTableau.rowYoungConjugator_youngBlocksEquiv,
      YoungTableau.rowYoungConjugator_youngBlocksEquiv, toTableau_apply, toTableau_apply]
    exact t.row_strict hj _

/-- For a row-standard tableau `t`, the permutation from `t` to the row-superstandard tableau
has minimal Coxeter length in its right coset under the Young subgroup of `shapePartition μ`.
This is the permutation in Murphy’s cellular basis (Mathas, Example 2.15). -/
theorem length_relabelPerm_rowSuperstandard_le_length_mul (t : RowStandardTableau μ)
    {v : Equiv.Perm (Fin μ.card)} (hv : v ∈ youngSubgroup (shapePartition μ)) :
    (permCoxeterSystem μ.card).length
        (YoungTableau.relabelPerm t.toTableau (StandardYoungTableau.rowSuperstandard μ).toTableau) ≤
      (permCoxeterSystem μ.card).length
        (v * YoungTableau.relabelPerm t.toTableau
          (StandardYoungTableau.rowSuperstandard μ).toTableau) := by
  let cs := permCoxeterSystem μ.card
  let d := YoungTableau.relabelPerm t.toTableau (StandardYoungTableau.rowSuperstandard μ).toTableau
  have hinv : d⁻¹ = YoungTableau.rowYoungConjugator t.toTableau :=
    (YoungTableau.relabelPerm_inv _ _).trans (YoungTableau.relabelPerm_rowSuperstandard _)
  have hnd : ∀ i ∈ youngParabolicSet (shapePartition μ), ¬ cs.IsLeftDescent d i := by
    intro i hi hd
    exact (cs.isMinimalCosetRep_iff.mp t.isMinimalCosetRep_rowYoungConjugator i hi)
      (hinv ▸ cs.isRightDescent_inv_iff.mpr hd)
  rw [← parabolic_youngParabolicSet_eq_youngSubgroup] at hv
  rw [cs.length_mul_of_forall_not_isLeftDescent hv hnd]
  exact Nat.le_add_left _ _

/-- Relabeling the row-superstandard tableau by a minimal left-coset representative `d` for
`youngParabolicSet (shapePartition μ)` produces a row-standard tableau directly, without sorting. -/
noncomputable def ofIsMinimalCosetRep {d : Equiv.Perm (Fin μ.card)}
    (hd : (permCoxeterSystem μ.card).IsMinimalCosetRep
      (youngParabolicSet (shapePartition μ)) d) :
    RowStandardTableau μ where
  toTableau := YoungTableau.relabel d (StandardYoungTableau.rowSuperstandard μ).toTableau
  row_strict' {i j₁ j₂} hlt hcell := by
    simp only [YoungTableau.relabel_apply]
    set s := StandardYoungTableau.rowSuperstandard μ
    set c₁ : ↥μ.cells := ⟨(i, j₁), μ.up_left_mem le_rfl hlt.le hcell⟩
    set c₂ : ↥μ.cells := ⟨(i, j₂), hcell⟩
    have hblk : youngBlock (shapePartition μ) (s.toTableau c₁) =
        youngBlock (shapePartition μ) (s.toTableau c₂) := by
      apply Fin.ext
      rw [← YoungTableau.rowIndex_rowSuperstandard, ← YoungTableau.rowIndex_rowSuperstandard,
        YoungTableau.rowIndex_apply, YoungTableau.rowIndex_apply]
    exact (isMinimalCosetRep_youngParabolicSet_iff (shapePartition μ) d).mp hd hblk
      (s.row_strict hlt hcell)

/-- The underlying tableau of `ofIsMinimalCosetRep hd` is `relabel d` applied to the
row-superstandard tableau. -/
@[simp]
theorem toTableau_ofIsMinimalCosetRep {d : Equiv.Perm (Fin μ.card)}
    (hd : (permCoxeterSystem μ.card).IsMinimalCosetRep
      (youngParabolicSet (shapePartition μ)) d) :
    (ofIsMinimalCosetRep hd).toTableau =
      YoungTableau.relabel d (StandardYoungTableau.rowSuperstandard μ).toTableau :=
  (rfl)

/-- **Bijection between row-standard `μ`-tableaux and minimal left-coset representatives of
`youngParabolicSet (shapePartition μ)`.** -/
noncomputable def minimalCosetRepEquiv (μ : YoungDiagram) :
    RowStandardTableau μ ≃
      {d : Equiv.Perm (Fin μ.card) //
        (permCoxeterSystem μ.card).IsMinimalCosetRep
          (youngParabolicSet (shapePartition μ)) d} where
  toFun t := ⟨YoungTableau.rowYoungConjugator t.toTableau, t.isMinimalCosetRep_rowYoungConjugator⟩
  invFun d := ofIsMinimalCosetRep d.property
  left_inv t := by
    refine ext fun c => ?_
    rw [← toTableau_apply, toTableau_ofIsMinimalCosetRep,
      YoungTableau.relabel_rowYoungConjugator_rowSuperstandard, toTableau_apply]
  right_inv _ := Subtype.ext (by simp)

/-- `minimalCosetRepEquiv` sends a row-standard tableau to its Young conjugator. -/
@[simp]
theorem minimalCosetRepEquiv_apply_coe (t : RowStandardTableau μ) :
    (minimalCosetRepEquiv μ t : Equiv.Perm (Fin μ.card)) =
      YoungTableau.rowYoungConjugator t.toTableau :=
  (rfl)

/-- The inverse of `minimalCosetRepEquiv` constructs `ofIsMinimalCosetRep`. -/
@[simp]
theorem minimalCosetRepEquiv_symm_apply
    (d : {d : Equiv.Perm (Fin μ.card) //
      (permCoxeterSystem μ.card).IsMinimalCosetRep
        (youngParabolicSet (shapePartition μ)) d}) :
    (minimalCosetRepEquiv μ).symm d = ofIsMinimalCosetRep d.property :=
  (rfl)

/-- `minimalCosetRepEquiv` sends the row-superstandard tableau to `1`. -/
@[simp]
theorem minimalCosetRepEquiv_rowSuperstandard (μ : YoungDiagram) :
    minimalCosetRepEquiv μ (rowSuperstandard μ) =
      ⟨1, (permCoxeterSystem μ.card).isMinimalCosetRep_one _⟩ := by
  apply Subtype.ext
  rw [minimalCosetRepEquiv_apply_coe, rowSuperstandard_toTableau,
    YoungTableau.rowYoungConjugator_rowSuperstandard]

/-- The Young conjugator carries the row-superstandard tableau to the given row-standard
tableau. -/
@[simp]
theorem rowYoungConjugator_smul_rowSuperstandard (t : RowStandardTableau μ) :
    YoungTableau.rowYoungConjugator t.toTableau • rowSuperstandard μ = t := by
  simp only [smul_def, rowSuperstandard_toTableau,
    YoungTableau.relabel_rowYoungConjugator_rowSuperstandard,
    YoungTableau.rowStandardize_toTableau]

open YoungTableau in
/-- Conjugating a permutation `b` by the Young conjugator `d(t)` and letting it act on `t` is
letting `d(t) b` act on the row superstandard tableau. -/
theorem rowYoungConjugator_conj_smul (t : RowStandardTableau μ) (b : Equiv.Perm (Fin μ.card)) :
    (rowYoungConjugator t.toTableau * b * (rowYoungConjugator t.toTableau)⁻¹) • t =
      (rowYoungConjugator t.toTableau * b) • rowSuperstandard μ := by
  calc
    _ = (rowYoungConjugator t.toTableau * b * (rowYoungConjugator t.toTableau)⁻¹) •
        (rowYoungConjugator t.toTableau • rowSuperstandard μ) :=
      congrArg _ t.rowYoungConjugator_smul_rowSuperstandard.symm
    _ = _ := by simp only [← mul_smul, inv_mul_cancel_right]

/-- **Acting on a row-standard tableau sends its Young conjugator to the minimal coset
representative of the translated conjugator.** -/
theorem rowYoungConjugator_smul (σ : Equiv.Perm (Fin μ.card)) (t : RowStandardTableau μ) :
    YoungTableau.rowYoungConjugator (σ • t).toTableau =
      (permCoxeterSystem μ.card).minimalCosetRep
        (youngParabolicSet (shapePartition μ))
        (σ * YoungTableau.rowYoungConjugator t.toTableau) := by
  rw [(permCoxeterSystem μ.card).eq_minimalCosetRep_iff]
  refine ⟨(σ • t).isMinimalCosetRep_rowYoungConjugator, ?_⟩
  rw [parabolic_youngParabolicSet_eq_youngSubgroup,
    ← YoungTableau.rowYoungConjugator_relabel σ t.toTableau,
    ← QuotientGroup.eq, ← YoungTableau.tabloid_def, ← YoungTableau.tabloid_def,
    YoungTableau.tabloid_eq_iff_rowIndex_eq, smul_def, YoungTableau.rowIndex_rowStandardize]

open YoungTableau in
open StandardYoungTableau in
/-- Transport of minimal row-coset representatives gives distinct row-standard tableaux.
The representatives are inverted because tableaux carry a left relabeling action. -/
theorem rowYoungConjugator_smul_inv_injective (t : RowStandardTableau μ) :
    Function.Injective (fun w : {w : Equiv.Perm (Fin μ.card) //
      ∀ k ∈ youngParabolicSet (shapePartition μ),
        ¬ (permCoxeterSystem μ.card).IsLeftDescent w k} =>
      (rowYoungConjugator t.toTableau * w.val⁻¹) • rowSuperstandard μ) := by
  intro w v h
  have hmin (u : {w : Equiv.Perm (Fin μ.card) //
      ∀ k ∈ youngParabolicSet (shapePartition μ),
        ¬ (permCoxeterSystem μ.card).IsLeftDescent w k}) :
      (permCoxeterSystem μ.card).IsMinimalCosetRep
        (youngParabolicSet (shapePartition μ)) u.val⁻¹ := by
    exact (permCoxeterSystem μ.card).isMinimalCosetRep_iff.mpr fun k hk hd =>
      u.property k hk ((permCoxeterSystem μ.card).isRightDescent_inv_iff.mp hd)
  dsimp only at h
  rw [mul_smul, mul_smul] at h
  have he := congrArg (fun u : RowStandardTableau μ => rowYoungConjugator u.toTableau)
    (smul_left_cancel (rowYoungConjugator t.toTableau) h)
  simp only [rowYoungConjugator_smul, rowSuperstandard_toTableau,
    rowYoungConjugator_rowSuperstandard, mul_one,
    (hmin w).minimalCosetRep_eq, (hmin v).minimalCosetRep_eq] at he
  exact Subtype.ext (inv_injective he)

open YoungTableau in
open StandardYoungTableau in
/-- The identity is the only minimal row shuffle whose transport fixes `t`. -/
@[simp]
theorem rowYoungConjugator_smul_inv_eq_self_iff (t : RowStandardTableau μ)
    {w : Equiv.Perm (Fin μ.card)}
    (hw : ∀ k ∈ youngParabolicSet (shapePartition μ),
      ¬ (permCoxeterSystem μ.card).IsLeftDescent w k) :
    (rowYoungConjugator t.toTableau * w⁻¹) • rowSuperstandard μ = t ↔ w = 1 := by
  have hid : (rowYoungConjugator t.toTableau * (1 : Equiv.Perm (Fin μ.card))⁻¹) •
      rowSuperstandard μ = t := by
    simp only [inv_one, mul_one, rowYoungConjugator_smul_rowSuperstandard]
  constructor
  · intro h
    exact congrArg Subtype.val (t.rowYoungConjugator_smul_inv_injective
      (a₁ := ⟨w, hw⟩)
      (a₂ := ⟨1, fun k _ => (permCoxeterSystem μ.card).not_isLeftDescent_one k⟩)
      (h.trans hid.symm))
  · rintro rfl
    exact hid

/-! ### Equivariant equivalence with tabloids -/

/-- **Bijection between row-standard `μ`-tableaux and `μ`-tabloids.** -/
noncomputable def tabloidEquiv (μ : YoungDiagram) :
    RowStandardTableau μ ≃ Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ) :=
  Equiv.ofBijective (fun t => YoungTableau.tabloid t.toTableau)
    ⟨fun t u h => by
      rwa [YoungTableau.tabloid_eq_iff_rowIndex_eq, rowIndex_eq_iff] at h,
    fun q => by
      obtain ⟨t₀, rfl⟩ := YoungTableau.tabloid_surjective q
      refine ⟨YoungTableau.rowStandardize t₀, ?_⟩
      rw [YoungTableau.tabloid_eq_iff_rowIndex_eq, YoungTableau.rowIndex_rowStandardize]⟩

/-- `tabloidEquiv` evaluates `YoungTableau.tabloid` on the underlying tableau. -/
@[simp]
theorem tabloidEquiv_apply (t : RowStandardTableau μ) :
    tabloidEquiv μ t = YoungTableau.tabloid t.toTableau :=
  (rfl)

/-- Acting on a row-standard tableau acts by left translation on its tabloid. -/
@[simp]
theorem tabloid_smul (σ : Equiv.Perm (Fin μ.card)) (t : RowStandardTableau μ) :
    YoungTableau.tabloid (σ • t).toTableau = σ • YoungTableau.tabloid t.toTableau := by
  rw [← YoungTableau.tabloid_relabel, YoungTableau.tabloid_eq_iff_rowIndex_eq, smul_def,
    YoungTableau.rowIndex_rowStandardize]

/-- `tabloidEquiv` is `Equiv.Perm (Fin μ.card)`-equivariant. -/
theorem tabloidEquiv_smul (σ : Equiv.Perm (Fin μ.card)) (t : RowStandardTableau μ) :
    tabloidEquiv μ (σ • t) = σ • tabloidEquiv μ t := by
  simp

/-- The number of row-standard `μ`-tableaux is the multinomial index `|μ|! / ∏ i, μ_i!`. -/
theorem card_rowStandardTableau (μ : YoungDiagram) :
    Fintype.card (RowStandardTableau μ) =
      μ.card.factorial / ((shapePartition μ).parts.map Nat.factorial).prod := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (tabloidEquiv μ),
    ← Subgroup.index_eq_card, youngSubgroup_index]

/-! ### Simple reflections and left descents on row-standard tableaux -/

/-- When `i` and `i + 1` lie in distinct rows of `t`, left multiplication by `s_i` agrees with
acting by `s_i` on `t` without row re-sorting. -/
theorem transposition_mul_rowYoungConjugator_of_rowIndex_ne {t : RowStandardTableau μ}
    {i : Fin (μ.card - 1)}
    (h : YoungTableau.rowIndex t.toTableau (strand i) ≠
      YoungTableau.rowIndex t.toTableau (strandSucc i)) :
    transposition i * YoungTableau.rowYoungConjugator t.toTableau =
      YoungTableau.rowYoungConjugator (transposition i • t).toTableau := by
  rw [← YoungTableau.rowYoungConjugator_relabel, transposition_eq_swap,
    ← toTableau_swap_smul_of_rowIndex_ne (by simp) h]

/-- **Minimality of `s_i * rowYoungConjugator t`:** left multiplication by `s_i` stays minimal in
its Young coset if and only if strands `i` and `i + 1` occupy distinct rows of `t`. -/
theorem isMinimalCosetRep_transposition_mul_rowYoungConjugator_iff
    (t : RowStandardTableau μ) (i : Fin (μ.card - 1)) :
    (permCoxeterSystem μ.card).IsMinimalCosetRep
      (youngParabolicSet (shapePartition μ))
      (transposition i * YoungTableau.rowYoungConjugator t.toTableau) ↔
        YoungTableau.rowIndex t.toTableau (strand i) ≠
          YoungTableau.rowIndex t.toTableau (strandSucc i) := by
  refine ⟨fun hmin hrow => ?_, fun hne => ?_⟩
  · have hfix : transposition i • t = t := by
      rw [transposition_eq_swap]
      exact swap_smul_eq_self_of_rowIndex_eq hrow
    have heq := rowYoungConjugator_smul (transposition i) t
    rw [hfix, hmin.minimalCosetRep_eq (permCoxeterSystem μ.card)] at heq
    have htr : transposition i = 1 := mul_right_cancel (heq.symm.trans (one_mul _).symm)
    have hst := Equiv.Perm.congr_fun htr (strand i)
    rw [transposition_apply_strand, Equiv.Perm.one_apply] at hst
    exact strand_ne_strandSucc i hst.symm
  · rw [transposition_mul_rowYoungConjugator_of_rowIndex_ne hne]
    exact (transposition i • t).isMinimalCosetRep_rowYoungConjugator

/-- **Left descents of `rowYoungConjugator t`:** `i` is a left descent of `rowYoungConjugator t` if
and only if `strandSucc i` (`i + 1`) lies in a strictly smaller-numbered (higher) row of `t` than
`strand i` (`i`). -/
theorem isLeftDescent_rowYoungConjugator_iff
    (t : RowStandardTableau μ) (i : Fin (μ.card - 1)) :
    (permCoxeterSystem μ.card).IsLeftDescent
      (YoungTableau.rowYoungConjugator t.toTableau) i ↔
        YoungTableau.rowIndex t.toTableau (strandSucc i) <
          YoungTableau.rowIndex t.toTableau (strand i) := by
  set d := YoungTableau.rowYoungConjugator t.toTableau
  rw [isLeftDescent_permCoxeterSystem_iff]
  have hx : YoungTableau.rowIndex t.toTableau (strandSucc i) =
      youngBlock (shapePartition μ) (d⁻¹ (strandSucc i)) := by
    have h := YoungTableau.rowIndex_rowYoungConjugator t.toTableau (d⁻¹ (strandSucc i))
    simpa only [d, Equiv.Perm.inv_def, Equiv.apply_symm_apply] using h
  have hy : YoungTableau.rowIndex t.toTableau (strand i) =
      youngBlock (shapePartition μ) (d⁻¹ (strand i)) := by
    have h := YoungTableau.rowIndex_rowYoungConjugator t.toTableau (d⁻¹ (strand i))
    simpa only [d, Equiv.Perm.inv_def, Equiv.apply_symm_apply] using h
  rw [hx, hy, ← Fin.lt_def]
  refine ⟨fun hlt => ?_, fun hlt => ?_⟩
  · refine lt_of_le_of_ne (youngBlock_mono (shapePartition μ) hlt.le) fun hblk => ?_
    have hdlt := (isMinimalCosetRep_youngParabolicSet_iff (shapePartition μ) d).mp
      t.isMinimalCosetRep_rowYoungConjugator hblk hlt
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hdlt
    exact lt_asymm hdlt (Fin.lt_def.mpr (by simp))
  · by_contra hle
    exact not_le_of_gt hlt (youngBlock_mono (shapePartition μ) (not_lt.mp hle))

end RowStandardTableau

namespace StandardYoungTableau

open YoungTableau

variable {μ : YoungDiagram}

/-- An admissible swap increases the conjugator length by one when the smaller label lies in
the higher row. -/
theorem length_rowYoungConjugator_swap_of_rowIndex_lt (t : StandardYoungTableau μ)
    (i : Fin (μ.card - 1)) (h : |axialDistance t.toTableau i (by omega)| ≠ 1)
    (hr : rowIndex t.toTableau (strand i) < rowIndex t.toTableau (strandSucc i)) :
    (permCoxeterSystem μ.card).length (rowYoungConjugator (t.swap i (by omega) h).toTableau) =
      (permCoxeterSystem μ.card).length (rowYoungConjugator t.toTableau) + 1 := by
  have hasc : ¬(permCoxeterSystem μ.card).IsLeftDescent (rowYoungConjugator t.toTableau) i := by
    rw [← toRowStandard_toTableau t, RowStandardTableau.isLeftDescent_rowYoungConjugator_iff]
    simpa only [toRowStandard_toTableau] using hr.not_gt
  have hlen := (permCoxeterSystem μ.card).not_isLeftDescent_iff.mp hasc
  simpa only [toTableau_swap, rowYoungConjugator_relabel, permCoxeterSystem_simple,
    transposition_eq_swap, mk_eq_strand, mk_eq_strandSucc] using hlen

/-- An admissible swap decreases the conjugator length by at most one. -/
theorem length_rowYoungConjugator_le_swap_add_one (t : StandardYoungTableau μ)
    (i : Fin (μ.card - 1)) (h : |axialDistance t.toTableau i (by omega)| ≠ 1) :
    (permCoxeterSystem μ.card).length (rowYoungConjugator t.toTableau) ≤
      (permCoxeterSystem μ.card).length (rowYoungConjugator (t.swap i (by omega) h).toTableau) +
        1 := by
  have hs := (permCoxeterSystem μ.card).length_simple_mul (rowYoungConjugator t.toTableau) i
  simp only [toTableau_swap, rowYoungConjugator_relabel, mk_eq_strand, mk_eq_strandSucc]
  rw [permCoxeterSystem_simple, transposition_eq_swap] at hs
  omega

end StandardYoungTableau

end TauCeti
