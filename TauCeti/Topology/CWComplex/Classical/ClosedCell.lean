/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Subcomplex
import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic

/-!
# Closed cells and closed sets of a CW complex

General facts comparing the open and closed cells of a relative CW complex `(C, D)` with closed
sets. In a Hausdorff space a closed set contains a closed cell as soon as it contains the open cell
(`Topology.RelCWComplex.closedCell_subset_iff`), so a closed set that contains every open cell it
meets gives a subcomplex (`Topology.RelCWComplex.Subcomplex.exists_coe_eq_base_union`).
-/

public section

open Metric Set

namespace Topology.RelCWComplex

variable {X : Type*} [TopologicalSpace X] {C D : Set X} [RelCWComplex C D]

/-- The open cell is the closed cell without its frontier. -/
theorem closedCell_sdiff_cellFrontier {n : ℕ} {i : cell C n} :
    closedCell n i \ cellFrontier n i = openCell n i := by
  rw [← cellFrontier_union_openCell_eq_closedCell, union_sdiff_left]
  exact (TauCeti.disjoint_cellFrontier_openCell le_rfl).symm.sdiff_eq_left

/-- A closed `0`-cell is an open `0`-cell: both are a point. -/
theorem closedCell_zero_eq_openCell {i : cell C 0} : closedCell 0 i = openCell 0 i := by
  rw [closedCell_zero_eq_singleton, openCell_zero_eq_singleton]

/-- An open cell that meets a closed `0`-cell is contained in it. -/
theorem openCell_subset_closedCell_zero {i : cell C 0} {m : ℕ} {j : cell C m}
    (h : (openCell m j ∩ closedCell 0 i).Nonempty) : openCell m j ⊆ closedCell 0 i := by
  rw [closedCell_zero_eq_openCell] at h ⊢
  cases eq_of_not_disjoint_openCell (not_disjoint_iff_nonempty_inter.2 h)
  rfl

variable [T2Space X]

/-- A closed set contains a closed cell exactly when it contains the open cell. -/
theorem closedCell_subset_iff {n : ℕ} {i : cell C n} {K : Set X} (hK : IsClosed K) :
    closedCell n i ⊆ K ↔ openCell n i ⊆ K := by
  rw [← closure_openCell_eq_closedCell, hK.closure_subset_iff]

/-- A closed subset `K` of a CW complex that contains every open cell it meets is, together with the
base, the underlying set of a subcomplex. -/
theorem Subcomplex.exists_coe_eq_base_union {K : Set X} (hK : IsClosed K) (hKC : K ⊆ C)
    (h : ∀ ⦃m : ℕ⦄ (j : cell C m), (openCell m j ∩ K).Nonempty → openCell m j ⊆ K) :
    ∃ E : Subcomplex C, (E : Set X) = D ∪ K := by
  refine ⟨Subcomplex.mk' C (D ∪ K) (fun m ↦ {j | openCell m j ⊆ K}) (fun m j ↦ ?_) ?_, rfl⟩
  · exact ((closedCell_subset_iff hK).2 j.property).trans subset_union_right
  · refine subset_antisymm (union_subset_union_right D (iUnion₂_subset fun m j ↦ j.property))
      (union_subset subset_union_left fun x hx ↦ ?_)
    rcases (union_iUnion_openCell_eq_complex (C := C)).superset (hKC hx) with hxD | hxj
    · exact .inl hxD
    · obtain ⟨m, j, hxj⟩ := mem_iUnion₂.1 hxj
      exact .inr (mem_iUnion₂.2 ⟨m, ⟨j, h j ⟨x, hxj, hx⟩⟩, hxj⟩)

end Topology.RelCWComplex
