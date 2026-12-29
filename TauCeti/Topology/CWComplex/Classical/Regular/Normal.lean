/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Subcomplex
import TauCeti.Topology.CWComplex.Classical.ClosedCell
import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
import TauCeti.Topology.CWComplex.Classical.Subcomplex

/-!
# CW complexes whose closed cells are subcomplexes

A CW complex is *normal* in the sense of Lundell and Weingram when each of its closed cells is the
underlying set of a subcomplex. This is a condition on the CW structure, unrelated to the
separation axiom `NormalSpace`, which every CW complex in a Hausdorff space satisfies. For a
complex relative to a base `D`, the condition is that each closed cell together with `D` is a
subcomplex.

Equivalently, a closed cell contains every open cell that it meets
(`Topology.RelCWComplex.isNormal_iff`). So in a normal complex the closed cells are organized by
inclusion alone: the frontier of a cell is the union of the closed cells it contains, all of smaller
dimension (`Topology.RelCWComplex.IsNormal.cellFrontier_eq_iUnion_closedCell`), and it is itself a
subcomplex (`Topology.RelCWComplex.IsNormal.exists_subcomplex_eq_cellFrontier`). For a relative
complex it is the union of the frontier with the base that is a subcomplex
(`Topology.RelCWComplex.IsNormal.exists_subcomplex_eq_base_union_cellFrontier`).

## Main definitions

* `Topology.RelCWComplex.IsNormal`: every closed cell, together with the base, is a subcomplex.

## Main results

* `Topology.RelCWComplex.IsNormal.exists_subcomplex_eq_base_union_closedCell`: in a normal complex,
  the union of the base and any closed cell is a subcomplex.
* `Topology.RelCWComplex.isNormal_iff`: normality in terms of open cells meeting closed cells.
* `Topology.RelCWComplex.IsNormal.closedCell_subset_cellFrontier`: in a normal complex, a closed
  cell whose open cell meets the frontier of another cell is contained in that frontier.
* `Topology.RelCWComplex.IsNormal.cellFrontier_eq_iUnion_closedCell`: the frontier of a cell is the
  union of the closed cells it contains.

## References

* A. T. Lundell, S. Weingram, *The Topology of CW Complexes*, Van Nostrand Reinhold (1969),
  Chapter III.
-/

public section

open Metric Set

namespace Topology.RelCWComplex

variable {X : Type*} [TopologicalSpace X] {C D : Set X}

section RelCWComplex

variable [RelCWComplex C D]

variable (C) in
/-- A relative CW complex `(C, D)` is **normal** if the union of `D` and any closed cell is the
underlying set of a subcomplex. For an absolute CW complex this says that every closed cell is a
subcomplex, see `Topology.RelCWComplex.IsNormal.exists_subcomplex_eq_closedCell`. -/
def IsNormal : Prop :=
  ∀ (n : ℕ) (i : cell C n), ∃ E : Subcomplex C, (E : Set X) = D ∪ closedCell n i

/-- The definition of normality, as an equivalence. In a Hausdorff space see also
`Topology.RelCWComplex.isNormal_iff`. -/
theorem isNormal_def :
    IsNormal C ↔
      ∀ (n : ℕ) (i : cell C n), ∃ E : Subcomplex C, (E : Set X) = D ∪ closedCell n i :=
  Iff.rfl

/-- In a normal relative CW complex, the union of the base and any closed cell is the underlying
set of a subcomplex. -/
theorem IsNormal.exists_subcomplex_eq_base_union_closedCell (hC : IsNormal C) (n : ℕ)
    (i : cell C n) : ∃ E : Subcomplex C, (E : Set X) = D ∪ closedCell n i :=
  hC n i

variable [T2Space X]

/-- A CW complex is normal if and only if every closed cell contains each open cell that it
meets. -/
theorem isNormal_iff : IsNormal C ↔ ∀ ⦃n : ℕ⦄ (i : cell C n) ⦃m : ℕ⦄ (j : cell C m),
    (openCell m j ∩ closedCell n i).Nonempty → openCell m j ⊆ closedCell n i := by
  refine ⟨fun h n i m j ⟨x, hxj, hxi⟩ ↦ ?_, fun h n i ↦
    Subcomplex.exists_coe_eq_base_union isClosed_closedCell (closedCell_subset_complex n i) (h i)⟩
  obtain ⟨E, hE⟩ := h n i
  have hj : openCell m j ⊆ D ∪ closedCell n i :=
    hE ▸ E.openCell_subset_of_mem ((E.mem_I_iff_of_mem_openCell hxj).2 (hE.superset (.inr hxi)))
  exact (disjointBase m j).subset_right_of_subset_union hj

namespace IsNormal

/-- In a normal CW complex, a closed cell contains every closed cell whose open cell it meets. -/
theorem closedCell_subset_closedCell (hC : IsNormal C) {n m : ℕ} {i : cell C n} {j : cell C m}
    (h : (openCell m j ∩ closedCell n i).Nonempty) : closedCell m j ⊆ closedCell n i :=
  (closedCell_subset_iff isClosed_closedCell).2 (isNormal_iff.1 hC i j h)

/-- In a normal CW complex, the frontier of a cell contains every closed cell whose open cell it
meets. -/
theorem closedCell_subset_cellFrontier (hC : IsNormal C) {n m : ℕ} {i : cell C n} {j : cell C m}
    (h : (openCell m j ∩ cellFrontier n i).Nonempty) : closedCell m j ⊆ cellFrontier n i := by
  have hij : Disjoint (openCell m j) (openCell n i) := by
    refine disjoint_openCell_of_ne ?_
    rintro ⟨⟩
    exact h.not_disjoint (TauCeti.disjoint_cellFrontier_openCell le_rfl).symm
  refine (closedCell_subset_iff isClosed_cellFrontier).2 (hij.subset_left_of_subset_union ?_)
  rw [cellFrontier_union_openCell_eq_closedCell]
  exact isNormal_iff.1 hC i j
    (h.mono (inter_subset_inter_right _ (cellFrontier_subset_closedCell n i)))

/-- In a normal relative CW complex, the frontier of an `n`-cell lies in the union of the base and
the closed cells of dimension less than `n` contained in it. -/
theorem cellFrontier_subset_base_union_iUnion_closedCell (hC : IsNormal C) (n : ℕ)
    (i : cell C n) :
    cellFrontier n i ⊆
      D ∪ ⋃ (m < n) (j : cell C m) (_ : closedCell m j ⊆ cellFrontier n i), closedCell m j := by
  intro x hx
  rcases mem_skeletonLT_iff.1 (cellFrontier_subset_skeletonLT n i hx) with hxD | ⟨m, hm, j, hxj⟩
  · exact .inl hxD
  · simp only [mem_union, mem_iUnion]
    exact .inr ⟨m, by exact_mod_cast hm, j, hC.closedCell_subset_cellFrontier ⟨x, hxj, hx⟩,
      openCell_subset_closedCell m j hxj⟩

/-- In a normal relative CW complex, the union of the base and the frontier of any cell is the
underlying set of a subcomplex. -/
theorem exists_subcomplex_eq_base_union_cellFrontier (hC : IsNormal C) (n : ℕ) (i : cell C n) :
    ∃ E : Subcomplex C, (E : Set X) = D ∪ cellFrontier n i :=
  Subcomplex.exists_coe_eq_base_union isClosed_cellFrontier (cellFrontier_subset_complex n i)
    fun m j h ↦ (openCell_subset_closedCell m j).trans (hC.closedCell_subset_cellFrontier h)

end IsNormal

end RelCWComplex

section CWComplex

variable [CWComplex C]

namespace IsNormal

/-- In a normal CW complex, every closed cell is the underlying set of a subcomplex. -/
theorem exists_subcomplex_eq_closedCell (hC : IsNormal C) (n : ℕ) (i : cell C n) :
    ∃ E : Subcomplex C, (E : Set X) = closedCell n i := by
  simpa only [empty_union] using hC.exists_subcomplex_eq_base_union_closedCell n i

variable [T2Space X]

/-- In a normal CW complex, the frontier of an `n`-cell is the union of the closed cells it
contains, all of which have dimension less than `n`. -/
theorem cellFrontier_eq_iUnion_closedCell (hC : IsNormal C) (n : ℕ) (i : cell C n) :
    cellFrontier n i =
      ⋃ (m < n) (j : cell C m) (_ : closedCell m j ⊆ cellFrontier n i), closedCell m j := by
  refine subset_antisymm ?_ (iUnion₂_subset fun m _ ↦ iUnion₂_subset fun j hj ↦ hj)
  simpa only [empty_union] using hC.cellFrontier_subset_base_union_iUnion_closedCell n i

/-- In a normal CW complex, the frontier of every cell is the underlying set of a subcomplex. -/
theorem exists_subcomplex_eq_cellFrontier (hC : IsNormal C) (n : ℕ) (i : cell C n) :
    ∃ E : Subcomplex C, (E : Set X) = cellFrontier n i := by
  simpa only [empty_union] using hC.exists_subcomplex_eq_base_union_cellFrontier n i

end IsNormal

end CWComplex

end Topology.RelCWComplex
