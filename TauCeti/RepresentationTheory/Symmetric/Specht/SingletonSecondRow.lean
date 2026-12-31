/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Rep.OfMulAction
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character
public import TauCeti.RepresentationTheory.Symmetric.Standard

/-!
# The Specht module of the shape `(N-1, 1)` is the standard representation

Throughout, `N` is the degree of the symmetric group, and `n` the parameter the declarations for
the concrete partition carry, so that `N = n + 2`.

Over any commutative ring `R`, the Specht module `S^{(N-1,1)}` is the **standard representation**
of `S_N`: the kernel of the coefficient sum on `R[Fin N]`.  This includes `N = 2`, when swapping
the two labels negates their basis difference.  The identification does not require `N` to be a
unit in `R`.  For instance, over `ZMod 3` the sum-zero plane `S^{(2,1)}` contains the invariant
line of constant vectors, rather than complementing it.

The shape is pinned by its row lengths: `μ.rowLen 1 = 1` says the second row is a single cell, and
`μ.rowLen 2 = 0` says there is no third row, so `μ` is a shape `(m, 1)`; the partition `(n+1, 1)`
of `n+2` is `TauCeti.Nat.Partition.singletonSecondRow n`, and both hypotheses hold for its diagram.
Everything is stated on the diagram, where the polytabloids live, and specialized to that partition
at the end.

Three facts about such a shape drive the whole file, and each is elementary once the two row
lengths are fixed.  The second row holds a single label, `TauCeti.YoungTableau.secondRowLabel`; the
first column holds exactly two, that one and `TauCeti.YoungTableau.firstColumnLabel`; and every
other nonempty column holds exactly one.  Hence the column group of a tableau is
`{1, (firstColumnLabel secondRowLabel)}` (`TauCeti.YoungTableau.mem_colSubgroup_iff`), so the
antisymmetrization defining the polytabloid has just two terms and

`e_t = {t} - (a b) · {t}`

is a **difference of two tabloid basis vectors**
(`TauCeti.YoungTableau.polytabloid_eq_single_sub_single`).  Differences of basis vectors span
exactly the vectors whose coefficients sum to zero, which is what
`TauCeti.augmentationSubrepresentation` is; and conversely the difference for any two distinct
tabloids is a polytabloid, because a tableau can be relabelled, without moving the label of its
short row, so that the top of its first column carries any prescribed other label.  The Specht
module is therefore the augmentation subrepresentation of the Young permutation module
(`TauCeti.spechtSubrepresentation_eq_augmentationSubrepresentation`), which is what
`TauCeti.standardRepresentation` is by definition.

To read that on the labels rather than on the tabloids, the file also names the tabloids of such a
shape by the labels: a tabloid splits the labels into the long row and a single short one, so it is
named by the label of the short row, equivariantly
(`TauCeti.labelTabloidEquiv`, `TauCeti.labelTabloid_smul`).  Transporting `R[Fin μ.card]` along
that naming carries the standard representation of `Fin μ.card` onto the Specht module
(`TauCeti.standardRepresentationEquivSpechtSubrepresentation`).  When `R` is nontrivial, the rank
is therefore `μ.card - 1`.  Relabelling along `YoungDiagram.card_ofPartition` states both results
for the partition `(n+1, 1)` itself.

The splitting `M^{(N-1,1)} = triv ⊕ standard` is proved **over `ℚ`** for the partition `(n+1, 1)` in
`TauCeti.RepresentationTheory.Symmetric.PermutationModule.SingletonSecondRow`; that file names the
tabloids by the labels through the Young subgroup, which is the stabilizer of a point, whereas the
naming here is built from the tableau combinatorics, so that it is available on the diagram the
polytabloids are indexed by.

## Main definitions

* `TauCeti.YoungTableau.secondRowLabel` and `TauCeti.YoungTableau.firstColumnLabel`: the label of
  the single cell of the second row, and the label above it.
* `TauCeti.labelTabloid` and `TauCeti.labelTabloidEquiv`: the tabloids of a shape `(m, 1)` are the
  labels, `TauCeti.labelTabloidRepresentationEquiv` being the induced identification of `M^μ` with
  the permutation module on the labels.
* `TauCeti.standardRepresentationEquivSpechtSubrepresentation`: **`S^{(N-1,1)}` is the standard
  representation**, and `TauCeti.standardRepresentationEquivSpechtModuleSingletonSecondRow` the
  same identification for the partition-indexed `TauCeti.spechtModule`.

## Main results

* `TauCeti.YoungTableau.mem_colSubgroup_iff`: the column group of a tableau of a shape `(m, 1)` has
  two elements, and `TauCeti.YoungTableau.rowSubgroup_eq_stabilizer`: its row group is the
  stabilizer of the label of the short row.
* `TauCeti.YoungTableau.polytabloid_eq_single_sub_single`: a polytabloid of such a shape is a
  difference of two tabloids, and `TauCeti.YoungTableau.tabloid_eq_iff_secondRowLabel_eq`: a
  tabloid is named by the label of its short row.
* `TauCeti.spechtSubrepresentation_eq_augmentationSubrepresentation`: **the Specht module of a
  shape `(m, 1)` is the augmentation subrepresentation of `M^μ`**.
* `TauCeti.finrank_spechtSubrepresentation_of_rowLen` and
  `TauCeti.finrank_spechtModule_singletonSecondRow`: over a nontrivial ring its rank is one less
  than the number of labels, so `S^{(n+1,1)}` has rank `n+1`.
* `TauCeti.spechtChar_singletonSecondRow`: the character of `S^{(n+1,1)}` over `ℚ` is the number of
  fixed points less one.

## References

* [G. D. James, *The Representation Theory of the Symmetric Groups*][james1978], Chapter 5, where
  `S^{(N-1,1)}` is identified with the standard representation.
* [W. Fulton, *Young Tableaux*][fulton1997], Section 7.2.
-/

public section

namespace TauCeti

variable {R : Type*} [CommRing R] {μ : YoungDiagram}

attribute [local instance] YoungTableau.decidablePredMemColSubgroup

namespace YoungTableau

/-! ## The two cells of the first column -/

private theorem oneZero_mem_cells (h1 : μ.rowLen 1 = 1) : ((1, 0) : ℕ × ℕ) ∈ μ.cells := by
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, h1]
  omega

private theorem zeroZero_mem_cells (h1 : μ.rowLen 1 = 1) : ((0, 0) : ℕ × ℕ) ∈ μ.cells := by
  have h := μ.rowLen_anti 0 1 (by omega)
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  omega

/-- The label a tableau puts in the single cell of the second row. -/
def secondRowLabel (h1 : μ.rowLen 1 = 1) (t : YoungTableau μ) : Fin μ.card :=
  t ⟨(1, 0), oneZero_mem_cells h1⟩

/-- The label a tableau puts in the top cell of the first column. -/
def firstColumnLabel (h1 : μ.rowLen 1 = 1) (t : YoungTableau μ) : Fin μ.card :=
  t ⟨(0, 0), zeroZero_mem_cells h1⟩

@[simp]
theorem rowIndex_secondRowLabel (h1 : μ.rowLen 1 = 1) (t : YoungTableau μ) :
    rowIndex t (secondRowLabel h1 t) = 1 :=
  rowIndex_apply t _

@[simp]
theorem colIndex_secondRowLabel (h1 : μ.rowLen 1 = 1) (t : YoungTableau μ) :
    colIndex t (secondRowLabel h1 t) = 0 :=
  colIndex_apply t _

@[simp]
theorem rowIndex_firstColumnLabel (h1 : μ.rowLen 1 = 1) (t : YoungTableau μ) :
    rowIndex t (firstColumnLabel h1 t) = 0 :=
  rowIndex_apply t _

@[simp]
theorem colIndex_firstColumnLabel (h1 : μ.rowLen 1 = 1) (t : YoungTableau μ) :
    colIndex t (firstColumnLabel h1 t) = 0 :=
  colIndex_apply t _

/-- Relabelling moves the second-row label along. -/
@[simp]
theorem secondRowLabel_relabel (h1 : μ.rowLen 1 = 1) (σ : Equiv.Perm (Fin μ.card))
    (t : YoungTableau μ) : secondRowLabel h1 (relabel σ t) = σ (secondRowLabel h1 t) :=
  relabel_apply σ t _

/-- Relabelling moves the top label of the first column along. -/
@[simp]
theorem firstColumnLabel_relabel (h1 : μ.rowLen 1 = 1) (σ : Equiv.Perm (Fin μ.card))
    (t : YoungTableau μ) : firstColumnLabel h1 (relabel σ t) = σ (firstColumnLabel h1 t) :=
  relabel_apply σ t _

/-- On a shape with no third row every label lies in the first or the second row. -/
theorem rowIndex_le_one (h2 : μ.rowLen 2 = 0) (t : YoungTableau μ) (k : Fin μ.card) :
    rowIndex t k ≤ 1 := by
  by_contra hk
  have hmem := rowIndex_colIndex_mem t k
  rw [YoungDiagram.mem_iff_lt_rowLen] at hmem
  have := μ.rowLen_anti 2 (rowIndex t k) (by omega)
  omega

private theorem colIndex_eq_zero_of_rowIndex_eq_one (h1 : μ.rowLen 1 = 1) (t : YoungTableau μ)
    {k : Fin μ.card} (hk : rowIndex t k = 1) : colIndex t k = 0 := by
  have hmem := rowIndex_colIndex_mem t k
  rw [hk, YoungDiagram.mem_iff_lt_rowLen, h1] at hmem
  omega

/-- **The second row holds exactly one label.** -/
theorem rowIndex_eq_one_iff (h1 : μ.rowLen 1 = 1) (t : YoungTableau μ) {k : Fin μ.card} :
    rowIndex t k = 1 ↔ k = secondRowLabel h1 t := by
  refine ⟨fun hk => rowIndex_colIndex_injective t ?_, fun hk => by rw [hk, rowIndex_secondRowLabel]⟩
  simp only [Prod.mk.injEq]
  exact ⟨by rw [hk, rowIndex_secondRowLabel],
    by rw [colIndex_eq_zero_of_rowIndex_eq_one h1 t hk, colIndex_secondRowLabel]⟩

/-- The second-row label and the top label of the first column are distinct: they lie in different
rows. -/
theorem secondRowLabel_ne_firstColumnLabel (h1 : μ.rowLen 1 = 1) (t : YoungTableau μ) :
    secondRowLabel h1 t ≠ firstColumnLabel h1 t := fun h => by
  have := rowIndex_secondRowLabel h1 t
  rw [h, rowIndex_firstColumnLabel] at this
  omega

/-- **The first column holds exactly two labels.** -/
theorem colIndex_eq_zero_iff (h1 : μ.rowLen 1 = 1) (h2 : μ.rowLen 2 = 0) (t : YoungTableau μ)
    {k : Fin μ.card} :
    colIndex t k = 0 ↔ k = firstColumnLabel h1 t ∨ k = secondRowLabel h1 t := by
  refine ⟨fun hk => ?_, ?_⟩
  · rcases Nat.lt_or_ge (rowIndex t k) 1 with hrow | hrow
    · refine Or.inl (rowIndex_colIndex_injective t ?_)
      simp only [Prod.mk.injEq]
      refine ⟨?_, by rw [hk, colIndex_firstColumnLabel]⟩
      rw [rowIndex_firstColumnLabel]
      omega
    · exact Or.inr ((rowIndex_eq_one_iff h1 t).mp
        (le_antisymm (rowIndex_le_one h2 t k) hrow))
  · rintro (rfl | rfl)
    · exact colIndex_firstColumnLabel h1 t
    · exact colIndex_secondRowLabel h1 t

/-! ## The row and the column group -/

/-- **On a shape `(m, 1)` the row group is the stabilizer of the second-row label.**  A permutation
keeps every label in its row exactly when it fixes the one label of the short row. -/
theorem rowSubgroup_eq_stabilizer (h1 : μ.rowLen 1 = 1) (h2 : μ.rowLen 2 = 0)
    (t : YoungTableau μ) :
    rowSubgroup t = MulAction.stabilizer (Equiv.Perm (Fin μ.card)) (secondRowLabel h1 t) := by
  ext σ
  rw [mem_rowSubgroup, MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]
  refine ⟨fun hσ => ?_, fun hσ k => ?_⟩
  · have h := hσ (secondRowLabel h1 t)
    rw [rowIndex_secondRowLabel] at h
    exact (rowIndex_eq_one_iff h1 t).mp h
  · rcases eq_or_ne k (secondRowLabel h1 t) with rfl | hk
    · rw [hσ]
    · have hk' : σ k ≠ secondRowLabel h1 t := fun h =>
        hk (σ.injective (h.trans hσ.symm))
      have h1k : rowIndex t k ≠ 1 := fun h => hk ((rowIndex_eq_one_iff h1 t).mp h)
      have h2k : rowIndex t (σ k) ≠ 1 := fun h => hk' ((rowIndex_eq_one_iff h1 t).mp h)
      have := rowIndex_le_one h2 t k
      have := rowIndex_le_one h2 t (σ k)
      omega

/-- **On a shape `(m, 1)` the column group has two elements**: the identity and the transposition
of the two labels of the first column. -/
theorem mem_colSubgroup_iff (h1 : μ.rowLen 1 = 1) (h2 : μ.rowLen 2 = 0) (t : YoungTableau μ)
    {σ : Equiv.Perm (Fin μ.card)} :
    σ ∈ colSubgroup t ↔
      σ = 1 ∨ σ = Equiv.swap (firstColumnLabel h1 t) (secondRowLabel h1 t) := by
  classical
  have hab : firstColumnLabel h1 t ≠ secondRowLabel h1 t :=
    (secondRowLabel_ne_firstColumnLabel h1 t).symm
  have hcola : colIndex t (firstColumnLabel h1 t) = 0 := colIndex_firstColumnLabel h1 t
  have hcolb : colIndex t (secondRowLabel h1 t) = 0 := colIndex_secondRowLabel h1 t
  rw [mem_colSubgroup]
  refine ⟨fun hσ => ?_, ?_⟩
  · -- away from the first column the fibers of the column index are singletons
    have hrow (j) (hj : colIndex t j ≠ 0) : rowIndex t j = 0 := by
      have hne : j ≠ secondRowLabel h1 t := fun h => hj (by rw [h, hcolb])
      have := rowIndex_le_one h2 t j
      have : rowIndex t j ≠ 1 := fun h => hne ((rowIndex_eq_one_iff h1 t).mp h)
      omega
    have hfix : ∀ k, colIndex t k ≠ 0 → σ k = k := fun k hk =>
      rowIndex_colIndex_injective t (by
        simp only [Prod.mk.injEq]
        exact ⟨by rw [hrow k hk, hrow (σ k) (by rw [hσ k]; exact hk)], hσ k⟩)
    -- on the first column it permutes the two labels there
    have hmem : ∀ k, colIndex t k = 0 →
        σ k = firstColumnLabel h1 t ∨ σ k = secondRowLabel h1 t := fun k hk =>
      (colIndex_eq_zero_iff h1 h2 t).mp (by rw [hσ k]; exact hk)
    rcases hmem _ hcola with hsa | hsa
    · refine Or.inl (Equiv.ext fun k => (?_ : σ k = k))
      rcases eq_or_ne (colIndex t k) 0 with hk | hk
      · rcases (colIndex_eq_zero_iff h1 h2 t).mp hk with rfl | rfl
        · exact hsa
        · rcases hmem _ hcolb with h | h
          · exact absurd (σ.injective (h.trans hsa.symm)) hab.symm
          · exact h
      · exact hfix k hk
    · refine Or.inr (Equiv.ext fun k => ?_)
      have hsb : σ (secondRowLabel h1 t) = firstColumnLabel h1 t := by
        rcases hmem _ hcolb with h | h
        · exact h
        · exact absurd (σ.injective (h.trans hsa.symm)) hab.symm
      rcases eq_or_ne (colIndex t k) 0 with hk | hk
      · rcases (colIndex_eq_zero_iff h1 h2 t).mp hk with rfl | rfl
        · rw [hsa, Equiv.swap_apply_left]
        · rw [hsb, Equiv.swap_apply_right]
      · have hka : k ≠ firstColumnLabel h1 t := fun h => hk (by rw [h, hcola])
        have hkb : k ≠ secondRowLabel h1 t := fun h => hk (by rw [h, hcolb])
        rw [hfix k hk, Equiv.swap_apply_of_ne_of_ne hka hkb]
  · rintro (rfl | rfl) k
    · rfl
    · rcases eq_or_ne k (firstColumnLabel h1 t) with rfl | hka
      · rw [Equiv.swap_apply_left, hcola, hcolb]
      · rcases eq_or_ne k (secondRowLabel h1 t) with rfl | hkb
        · rw [Equiv.swap_apply_right, hcola, hcolb]
        · rw [Equiv.swap_apply_of_ne_of_ne hka hkb]

/-! ## The polytabloid of a shape `(m, 1)` -/

/-- The transposition of the two labels of the first column does move the tabloid: the two labels
lie in different rows. -/
theorem swap_smul_tabloid_ne (h1 : μ.rowLen 1 = 1) (h2 : μ.rowLen 2 = 0) (t : YoungTableau μ) :
    Equiv.swap (firstColumnLabel h1 t) (secondRowLabel h1 t) • tabloid t ≠ tabloid t := by
  rw [Ne, smul_tabloid_eq_self_iff, rowSubgroup_eq_stabilizer h1 h2 t,
    MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def, Equiv.swap_apply_right]
  exact (secondRowLabel_ne_firstColumnLabel h1 t).symm

/-- **The polytabloid of a shape `(m, 1)` is a difference of two tabloids.**  The column group of
`t` consists of the identity and the transposition of the two labels of the first column, so the
antisymmetrization of `{t}` has just two terms, with opposite signs. -/
theorem polytabloid_eq_single_sub_single (h1 : μ.rowLen 1 = 1) (h2 : μ.rowLen 2 = 0)
    (t : YoungTableau μ) :
    polytabloid (R := R) t = MonoidAlgebra.single (tabloid t) (1 : R) -
      MonoidAlgebra.single
        (Equiv.swap (firstColumnLabel h1 t) (secondRowLabel h1 t) • tabloid t) (1 : R) := by
  have hab : firstColumnLabel h1 t ≠ secondRowLabel h1 t :=
    (secondRowLabel_ne_firstColumnLabel h1 t).symm
  let τ : colSubgroup t :=
    ⟨Equiv.swap (firstColumnLabel h1 t) (secondRowLabel h1 t),
      (mem_colSubgroup_iff h1 h2 t).mpr (Or.inr rfl)⟩
  have hne : τ ≠ 1 := fun h => hab (Equiv.swap_eq_one_iff.mp (congrArg Subtype.val h))
  rw [polytabloid_eq_sum, Fintype.sum_eq_add 1 τ hne.symm ?_]
  · simp [τ, hab, sub_eq_add_neg]
  · intro q hq
    rcases (mem_colSubgroup_iff h1 h2 t).mp q.property with h | h
    · exact (hq.1 (Subtype.ext h)).elim
    · exact (hq.2 (Subtype.ext h)).elim

/-- **A tabloid of a shape `(m, 1)` is named by the label of its short row.** -/
theorem tabloid_eq_iff_secondRowLabel_eq (h1 : μ.rowLen 1 = 1) (h2 : μ.rowLen 2 = 0)
    {t u : YoungTableau μ} :
    tabloid t = tabloid u ↔ secondRowLabel h1 t = secondRowLabel h1 u := by
  rw [tabloid_eq_iff_rowIndex_eq]
  refine ⟨fun h => ?_, fun h => funext fun k => ?_⟩
  · have hk : rowIndex u (secondRowLabel h1 t) = 1 := by
      rw [← congrFun h (secondRowLabel h1 t), rowIndex_secondRowLabel]
    exact (rowIndex_eq_one_iff h1 u).mp hk
  · have ht := rowIndex_le_one h2 t k
    have hu := rowIndex_le_one h2 u k
    rcases eq_or_ne k (secondRowLabel h1 t) with rfl | hk
    · rw [rowIndex_secondRowLabel, h, rowIndex_secondRowLabel]
    · have htk : rowIndex t k ≠ 1 := fun hh => hk ((rowIndex_eq_one_iff h1 t).mp hh)
      have huk : rowIndex u k ≠ 1 := fun hh =>
        hk (((rowIndex_eq_one_iff h1 u).mp hh).trans h.symm)
      omega

end YoungTableau

/-! ## The Specht module of a shape `(m, 1)` -/

open YoungTableau

/-- If the second row is nonempty, a transposition in the first column pairs the terms of the
polytabloid with opposite signs, so its coefficient sum vanishes even in characteristic two. -/
theorem polytabloid_mem_augmentationSubrepresentation (h1 : 0 < μ.rowLen 1)
    (t : YoungTableau μ) :
    polytabloid (R := R) t ∈ augmentationSubrepresentation R (Equiv.Perm (Fin μ.card))
      (Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ)) := by
  have hcol : Fintype.card Unit < μ.colLen 0 := by
    simpa using YoungDiagram.rowLen_pos_iff.mp h1
  obtain ⟨x, y, hx, hy, hxy, -⟩ := exists_ne_and_apply_eq_of_lt_colLen t hcol fun _ => ()
  have hzero : (Representation.trivial R (Equiv.Perm (Fin μ.card)) R).asAlgebraHom
      (columnAntisymmetrizer (R := R) t) 1 = 0 := by
    rw [columnAntisymmetrizer_eq_subgroupCharSum]
    exact asAlgebraHom_subgroupCharSum_apply_eq_zero_of_orderOf_eq_two _ _ _
      (swap_mem_colSubgroup (hx.trans hy.symm)) (Equiv.Perm.IsSwap.orderOf ⟨x, y, hxy, rfl⟩)
      (by simp [signLinearCharacter_swap hxy]) (by simp)
  rw [asAlgebraHom_columnAntisymmetrizer_apply] at hzero
  rw [mem_augmentationSubrepresentation_iff, polytabloid_eq_sum, map_sum]
  simpa only [map_smul, ← MonoidAlgebra.basis_apply, Module.Basis.sumCoords_self_apply,
    Representation.trivial_apply] using hzero

/-- **Every difference of two tabloids of a shape `(m, 1)` lies in the Specht module.**  For
distinct tabloids the difference is a polytabloid: relabel a tableau for the first tabloid so
that the top of its first column carries the short-row label of the second tabloid, without moving
its own short-row label. -/
theorem single_sub_single_mem_spechtSubrepresentation (h1 : μ.rowLen 1 = 1) (h2 : μ.rowLen 2 = 0)
    (X Y : Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ)) :
    MonoidAlgebra.single X (1 : R) - MonoidAlgebra.single Y 1 ∈
      spechtSubrepresentation (R := R) μ := by
  rcases eq_or_ne X Y with rfl | hXY
  · rw [sub_self]
    exact Submodule.zero_mem _
  obtain ⟨t, rfl⟩ := tabloid_surjective X
  obtain ⟨u, rfl⟩ := tabloid_surjective Y
  have hbc : secondRowLabel h1 t ≠ secondRowLabel h1 u := fun h =>
    hXY ((tabloid_eq_iff_secondRowLabel_eq h1 h2).mpr h)
  obtain ⟨σ, hσa, hσb⟩ : ∃ σ : Equiv.Perm (Fin μ.card),
      σ (firstColumnLabel h1 t) = secondRowLabel h1 u ∧
        σ (secondRowLabel h1 t) = secondRowLabel h1 t :=
    ⟨Equiv.swap (firstColumnLabel h1 t) (secondRowLabel h1 u), Equiv.swap_apply_left _ _,
      Equiv.swap_apply_of_ne_of_ne (secondRowLabel_ne_firstColumnLabel h1 t) hbc⟩
  have hsecond : secondRowLabel h1 (relabel σ t) = secondRowLabel h1 t := by
    rw [secondRowLabel_relabel, hσb]
  have hfirst : firstColumnLabel h1 (relabel σ t) = secondRowLabel h1 u := by
    rw [firstColumnLabel_relabel, hσa]
  have htab : tabloid (relabel σ t) = tabloid t :=
    (tabloid_eq_iff_secondRowLabel_eq h1 h2).mpr hsecond
  have hswaptab :
      Equiv.swap (secondRowLabel h1 u) (secondRowLabel h1 t) • tabloid t = tabloid u := by
    rw [← tabloid_relabel]
    refine (tabloid_eq_iff_secondRowLabel_eq h1 h2).mpr ?_
    rw [secondRowLabel_relabel, Equiv.swap_apply_right]
  have hpoly := polytabloid_eq_single_sub_single (R := R) h1 h2 (relabel σ t)
  rw [hfirst, hsecond, htab, hswaptab] at hpoly
  rw [← hpoly]
  exact polytabloid_mem_spechtSubrepresentation _

/-- **The Specht module of a shape `(m, 1)` is the standard representation of the tabloids.**  The
polytabloids are exactly the differences of basis vectors for distinct tabloids, and those span
the subrepresentation on which the coefficients sum to zero.

Since `TauCeti.standardRepresentation` is by definition the action carried by the augmentation
subrepresentation of a permutation module, this is the identification `S^μ = standard`,
read on the tabloids; `TauCeti.labelTabloidEquiv` names the tabloids by the labels. -/
theorem spechtSubrepresentation_eq_augmentationSubrepresentation (h1 : μ.rowLen 1 = 1)
    (h2 : μ.rowLen 2 = 0) :
    spechtSubrepresentation (R := R) μ =
      augmentationSubrepresentation R (Equiv.Perm (Fin μ.card))
        (Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ)) := by
  refine Subrepresentation.toSubmodule_injective (le_antisymm ?_ ?_)
  · rw [spechtSubrepresentation_toSubmodule, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact polytabloid_mem_augmentationSubrepresentation (by omega) t
  · obtain ⟨t₀⟩ := YoungTableau.nonempty μ
    rw [toSubmodule_augmentationSubrepresentation,
      (MonoidAlgebra.basis _ R).ker_sumCoords_eq_span (tabloid t₀), Submodule.span_le]
    rintro _ ⟨X, rfl⟩
    exact single_sub_single_mem_spechtSubrepresentation h1 h2 X (tabloid t₀)

/-! ## The tabloids of a shape `(m, 1)` are the labels -/

/-- **The tabloid named by a label**: the tabloid of a shape `(m, 1)` whose short row carries the
prescribed label.  Relabelling a tableau of the shape by the transposition carrying its own
short-row label to the prescribed one produces it; which tableau is relabelled is irrelevant, since
a tabloid of such a shape is named by the label of its short row, so the naming is canonical
(`TauCeti.labelTabloid_eq_tabloid_relabel`). -/
noncomputable def labelTabloid (h1 : μ.rowLen 1 = 1) (k : Fin μ.card) :
    Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ) :=
  tabloid (relabel (Equiv.swap (secondRowLabel h1 (YoungTableau.nonempty μ).some) k)
    (YoungTableau.nonempty μ).some)

/-- The tableau `TauCeti.labelTabloid` relabels is the one `TauCeti.YoungTableau.nonempty`
chooses; `TauCeti.labelTabloid_eq_tabloid_relabel` is the statement freed of that choice. -/
private theorem labelTabloid_def (h1 : μ.rowLen 1 = 1) (k : Fin μ.card) :
    labelTabloid h1 k =
      tabloid (relabel (Equiv.swap (secondRowLabel h1 (YoungTableau.nonempty μ).some) k)
        (YoungTableau.nonempty μ).some) :=
  -- `(rfl)`, not `rfl`: the body of `labelTabloid` is not `@[expose]`d, so this must not be
  -- inferred `@[defeq]`.
  (rfl)

/-- Relabelling a tableau by the transposition carrying the label of its short row to `k` puts `k`
in its short row. -/
private theorem secondRowLabel_relabel_swap (h1 : μ.rowLen 1 = 1) (t : YoungTableau μ)
    (k : Fin μ.card) :
    secondRowLabel h1 (relabel (Equiv.swap (secondRowLabel h1 t) k) t) = k := by
  rw [secondRowLabel_relabel, Equiv.swap_apply_left]

/-- **The tabloid named by a label is read off any tableau of the shape**: relabel it by the
transposition carrying the label of its short row to the prescribed one. -/
theorem labelTabloid_eq_tabloid_relabel (h1 : μ.rowLen 1 = 1) (h2 : μ.rowLen 2 = 0)
    (t : YoungTableau μ) (k : Fin μ.card) :
    labelTabloid h1 k = tabloid (relabel (Equiv.swap (secondRowLabel h1 t) k) t) := by
  rw [labelTabloid_def, tabloid_eq_iff_secondRowLabel_eq h1 h2, secondRowLabel_relabel_swap,
    secondRowLabel_relabel_swap]

theorem labelTabloid_bijective (h1 : μ.rowLen 1 = 1) (h2 : μ.rowLen 2 = 0) :
    Function.Bijective (labelTabloid h1) := by
  obtain ⟨t⟩ := YoungTableau.nonempty μ
  constructor
  · intro k l hkl
    rw [labelTabloid_eq_tabloid_relabel h1 h2 t, labelTabloid_eq_tabloid_relabel h1 h2 t,
      tabloid_eq_iff_secondRowLabel_eq h1 h2, secondRowLabel_relabel_swap,
      secondRowLabel_relabel_swap] at hkl
    exact hkl
  · intro X
    obtain ⟨u, rfl⟩ := tabloid_surjective X
    refine ⟨secondRowLabel h1 u, ?_⟩
    rw [labelTabloid_eq_tabloid_relabel h1 h2 u, tabloid_eq_iff_secondRowLabel_eq h1 h2,
      secondRowLabel_relabel_swap]

/-- Naming a tabloid by the label of its short row is equivariant.  The left-hand side is stated
with `σ k` rather than the `σ • k` of the equivariance interfaces, since `Equiv.Perm.smul_def`
is `simp`; the two are definitionally equal. -/
@[simp]
theorem labelTabloid_smul (h1 : μ.rowLen 1 = 1) (h2 : μ.rowLen 2 = 0)
    (σ : Equiv.Perm (Fin μ.card)) (k : Fin μ.card) :
    labelTabloid h1 (σ k) = σ • labelTabloid h1 k := by
  obtain ⟨t⟩ := YoungTableau.nonempty μ
  rw [labelTabloid_eq_tabloid_relabel h1 h2 t, labelTabloid_eq_tabloid_relabel h1 h2 t,
    ← tabloid_relabel, tabloid_eq_iff_secondRowLabel_eq h1 h2, secondRowLabel_relabel_swap]
  simp

/-- **The tabloids of a shape `(m, 1)` are the labels.**  A tabloid of such a shape splits the
labels into a long row and a single short one, so it is named by the label of the short row. -/
noncomputable def labelTabloidEquiv (h1 : μ.rowLen 1 = 1) (h2 : μ.rowLen 2 = 0) :
    Fin μ.card ≃ (Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ)) :=
  Equiv.ofBijective _ (labelTabloid_bijective h1 h2)

@[simp]
theorem labelTabloidEquiv_apply (h1 : μ.rowLen 1 = 1) (h2 : μ.rowLen 2 = 0) (k : Fin μ.card) :
    labelTabloidEquiv h1 h2 k = labelTabloid h1 k :=
  -- `(rfl)`, not `rfl`: the body of `labelTabloidEquiv` is not `@[expose]`d.
  (rfl)

/-- The naming of the tabloids by the labels, read backwards: the label naming a tabloid is the
label of the short row of any tableau representing it. -/
@[simp]
theorem labelTabloidEquiv_symm_tabloid (h1 : μ.rowLen 1 = 1) (h2 : μ.rowLen 2 = 0)
    (u : YoungTableau μ) :
    (labelTabloidEquiv h1 h2).symm (tabloid u) = secondRowLabel h1 u := by
  rw [Equiv.symm_apply_eq, labelTabloidEquiv_apply, labelTabloid_eq_tabloid_relabel h1 h2 u,
    tabloid_eq_iff_secondRowLabel_eq h1 h2, secondRowLabel_relabel_swap]

/-- **The Young permutation module of a shape `(m, 1)` is the permutation module on the labels.** -/
noncomputable def labelTabloidRepresentationEquiv (h1 : μ.rowLen 1 = 1) (h2 : μ.rowLen 2 = 0) :
    (Representation.ofMulAction R (Equiv.Perm (Fin μ.card)) (Fin μ.card)).Equiv
      (permutationModule (R := R) (shapePartition μ)).ρ :=
  ofMulActionEquivCongr R (labelTabloidEquiv h1 h2) fun g k => by
    rw [labelTabloidEquiv_apply, labelTabloidEquiv_apply]
    exact labelTabloid_smul h1 h2 g k

@[simp]
theorem labelTabloidRepresentationEquiv_apply_single (h1 : μ.rowLen 1 = 1) (h2 : μ.rowLen 2 = 0)
    (k : Fin μ.card) (r : R) :
    labelTabloidRepresentationEquiv h1 h2 (MonoidAlgebra.single k r) =
      MonoidAlgebra.single (labelTabloid h1 k) r := by
  rw [labelTabloidRepresentationEquiv, ofMulActionEquivCongr_apply_single, labelTabloidEquiv_apply]

/-- The transport of `R[Fin μ.card]` onto the Young permutation module carries the augmentation
subrepresentation of the labels onto the Specht module of the shape. -/
private theorem map_augmentationSubrepresentation (h1 : μ.rowLen 1 = 1) (h2 : μ.rowLen 2 = 0) :
    Submodule.map (labelTabloidRepresentationEquiv (R := R) h1 h2).toLinearMap
        (augmentationSubrepresentation R (Equiv.Perm (Fin μ.card)) (Fin μ.card)).toSubmodule =
      (spechtSubrepresentation (R := R) μ).toSubmodule := by
  have hsum : (MonoidAlgebra.basis
        (Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ)) R).sumCoords ∘ₗ
        (labelTabloidRepresentationEquiv (R := R) h1 h2).toLinearMap =
      (MonoidAlgebra.basis (Fin μ.card) R).sumCoords := by
    refine (MonoidAlgebra.basis (Fin μ.card) R).ext fun k => ?_
    rw [LinearMap.comp_apply, Representation.Equiv.coe_toLinearMap, MonoidAlgebra.basis_apply,
      labelTabloidRepresentationEquiv_apply_single]
    simp only [← MonoidAlgebra.basis_apply, Module.Basis.sumCoords_self_apply]
  rw [spechtSubrepresentation_eq_augmentationSubrepresentation h1 h2,
    toSubmodule_augmentationSubrepresentation, toSubmodule_augmentationSubrepresentation,
    ← hsum, LinearMap.ker_comp]
  exact Submodule.map_comap_eq_of_surjective
    (labelTabloidRepresentationEquiv (R := R) h1 h2).toLinearEquiv.surjective _

/-- **The Specht module of a shape `(m, 1)` is the standard representation.**  Naming the tabloids
by the labels of their short rows carries `R[Fin μ.card]` onto the Young permutation module and its
augmentation subrepresentation -- the standard representation -- onto the Specht module, which
`TauCeti.spechtSubrepresentation_eq_augmentationSubrepresentation` identifies as the augmentation
subrepresentation on the tabloids. -/
noncomputable def standardRepresentationEquivSpechtSubrepresentation (h1 : μ.rowLen 1 = 1)
    (h2 : μ.rowLen 2 = 0) :
    (standardRepresentation R (Fin μ.card)).Equiv
      (spechtSubrepresentation (R := R) μ).toRepresentation :=
  Representation.Equiv.mk
    ((labelTabloidRepresentationEquiv (R := R) h1 h2).toLinearEquiv.ofSubmodules _ _
      (map_augmentationSubrepresentation h1 h2))
    fun g => LinearMap.ext fun v => Subtype.ext <| by
      simp only [← toRepresentation_augmentationSubrepresentation, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.ofSubmodules_apply,
        Subrepresentation.toRepresentation_apply, LinearMap.coe_restrict_apply,
        Representation.Equiv.toLinearEquiv_apply]
      exact Representation.IntertwiningMap.isIntertwining _ _
        (labelTabloidRepresentationEquiv (R := R) h1 h2).toIntertwiningMap g v

/-- The underlying equivalence of the identification is the transport of the tabloids. -/
@[simp]
theorem coe_standardRepresentationEquivSpechtSubrepresentation_apply (h1 : μ.rowLen 1 = 1)
    (h2 : μ.rowLen 2 = 0)
    (v : (augmentationSubrepresentation R (Equiv.Perm (Fin μ.card)) (Fin μ.card)).toSubmodule) :
    (standardRepresentationEquivSpechtSubrepresentation h1 h2 v :
        (permutationModule (R := R) (shapePartition μ)).V) =
      labelTabloidRepresentationEquiv h1 h2 (v : MonoidAlgebra R (Fin μ.card)) :=
  -- `(rfl)`, not `rfl`: the body of the equivalence is not `@[expose]`d.
  (rfl)

/-- The identification of the Specht module with the standard representation, read on `Fin N`
along an identification `μ.card = N` of the labels.  This is the shape in which the
partition-indexed `TauCeti.spechtModule`, which relabels the symmetric group along
`YoungDiagram.card_ofPartition`, consumes it. -/
private noncomputable def standardRepresentationEquivSpechtSubrepresentationOfCard {N : ℕ}
    (h1 : μ.rowLen 1 = 1) (h2 : μ.rowLen 2 = 0) (hN : μ.card = N) :
    (standardRepresentation R (Fin N)).Equiv
      ((spechtSubrepresentation (R := R) μ).toRepresentation.comp
        (finCongr hN.symm).permCongrHom.toMonoidHom) := by
  subst hN
  exact standardRepresentationEquivSpechtSubrepresentation h1 h2

private theorem coe_standardRepresentationEquivSpechtSubrepresentationOfCard_apply {N : ℕ}
    (h1 : μ.rowLen 1 = 1) (h2 : μ.rowLen 2 = 0) (hN : μ.card = N)
    (v : (augmentationSubrepresentation R (Equiv.Perm (Fin N)) (Fin N)).toSubmodule) :
    (standardRepresentationEquivSpechtSubrepresentationOfCard h1 h2 hN v :
        (permutationModule (R := R) (shapePartition μ)).V) =
      labelTabloidRepresentationEquiv h1 h2
        (MonoidAlgebra.mapDomainLinearEquiv R R (finCongr hN.symm)
          (v : MonoidAlgebra R (Fin N))) := by
  subst hN
  -- the relabelling is then the identity, but only propositionally: it maps the support along
  -- `Equiv.refl` rather than leaving it alone
  have hrefl : (MonoidAlgebra.mapDomainLinearEquiv R R (finCongr (rfl : μ.card = μ.card)))
      (v : MonoidAlgebra R (Fin μ.card)) = (v : MonoidAlgebra R (Fin μ.card)) := by
    simp [MonoidAlgebra.mapDomainLinearEquiv]
  rw [hrefl]
  exact coe_standardRepresentationEquivSpechtSubrepresentation_apply h1 h2 v

/-- Over a nontrivial commutative ring the Specht module of a shape `(m, 1)` has rank one less
than the number of labels. -/
theorem finrank_spechtSubrepresentation_of_rowLen [Nontrivial R] (h1 : μ.rowLen 1 = 1)
    (h2 : μ.rowLen 2 = 0) :
    Module.finrank R (spechtSubrepresentation (R := R) μ).toSubmodule = μ.card - 1 := by
  let e := standardRepresentationEquivSpechtSubrepresentation (R := R) h1 h2
  rw [← e.toLinearEquiv.finrank_eq, finrank_augmentationSubrepresentation, Fintype.card_fin]

/-! ## The shape `(n+1, 1)` -/

-- A pre-lemma (`simp↓`): otherwise `simp` first rewrites the carrier of `spechtModule _` to that
-- of the Specht subrepresentation by `FGModuleCat.of_carrier`, and then, wherever
-- `TauCeti.finrank_spechtSubrepresentation` is imported, the dimension to a `standardCount`, so
-- the plain left-hand side is never looked up. The pattern follows #8642.
/-- **`S^{(n+1,1)}` has rank `n + 1`** over a nontrivial commutative ring. -/
@[simp↓]
theorem finrank_spechtModule_singletonSecondRow [Nontrivial R] (n : ℕ) :
    Module.finrank R (spechtModule (R := R) (Nat.Partition.singletonSecondRow n)) = n + 1 := by
  exact (finrank_spechtSubrepresentation_of_rowLen (R := R)
    (YoungDiagram.rowLen_ofPartition_singletonSecondRow_one n)
    (YoungDiagram.rowLen_ofPartition_singletonSecondRow_two n)).trans
      (by rw [YoungDiagram.card_ofPartition]; omega)

/-- **`S^{(n+1,1)}` is the standard representation** over any commutative ring.  This is
`TauCeti.standardRepresentationEquivSpechtSubrepresentation` for the shape `(n+1, 1)`, with the
symmetric group on the labels of the diagram identified with `S_{n+2}` along
`YoungDiagram.card_ofPartition`, the relabelling `TauCeti.spechtModule` is defined by. -/
noncomputable def standardRepresentationEquivSpechtModuleSingletonSecondRow (n : ℕ) :
    (standardRepresentation R (Fin (n + 2))).Equiv
      (spechtModule (R := R) (Nat.Partition.singletonSecondRow n)).ρ :=
  standardRepresentationEquivSpechtSubrepresentationOfCard
    (YoungDiagram.rowLen_ofPartition_singletonSecondRow_one n)
    (YoungDiagram.rowLen_ofPartition_singletonSecondRow_two n)
    (YoungDiagram.card_ofPartition _)

/-- The identification of `S^{(n+1,1)}` with the standard representation is the transport of the
tabloids, read on the labels of the diagram along `YoungDiagram.card_ofPartition`. -/
@[simp]
theorem coe_standardRepresentationEquivSpechtModuleSingletonSecondRow_apply (n : ℕ)
    (v : (augmentationSubrepresentation R (Equiv.Perm (Fin (n + 2))) (Fin (n + 2))).toSubmodule) :
    (standardRepresentationEquivSpechtModuleSingletonSecondRow n v :
        (permutationModule (R := R)
          (shapePartition (YoungDiagram.ofPartition (Nat.Partition.singletonSecondRow n)))).V) =
      labelTabloidRepresentationEquiv (YoungDiagram.rowLen_ofPartition_singletonSecondRow_one n)
        (YoungDiagram.rowLen_ofPartition_singletonSecondRow_two n)
        (MonoidAlgebra.mapDomainLinearEquiv R R
          (finCongr (YoungDiagram.card_ofPartition (Nat.Partition.singletonSecondRow n)).symm)
          (v : MonoidAlgebra R (Fin (n + 2)))) :=
  coe_standardRepresentationEquivSpechtSubrepresentationOfCard_apply _ _ _ v

/-- **The character of `S^{(n+1,1)}`** over `ℚ` at a permutation is the number of its fixed points
less one. -/
@[simp]
theorem spechtChar_singletonSecondRow (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) :
    spechtChar (Nat.Partition.singletonSecondRow n) σ =
      (Nat.card {x : Fin (n + 2) // σ x = x} : ℤ) - 1 := by
  have h := congrFun (Representation.char_iso
    (standardRepresentationEquivSpechtModuleSingletonSecondRow (R := ℚ) n)) σ
  simp only [char_standardRepresentation, char_ofMulAction, Equiv.Perm.smul_def] at h
  apply Int.cast_injective (α := ℚ)
  rw [spechtChar_cast, Int.cast_sub, Int.cast_natCast, Int.cast_one, h, FDRep.character,
    Representation.character]

end TauCeti
