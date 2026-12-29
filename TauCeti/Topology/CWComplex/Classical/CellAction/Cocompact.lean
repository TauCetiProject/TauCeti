/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.Cocompact.Basic
public import TauCeti.Topology.CWComplex.Classical.CellAction.Cellular
import TauCeti.Topology.CWComplex.Classical.CompactSupport

/-!
# Cocompact cellular actions

A cellular action of a group on a CW complex with finitely many orbits of cells is cocompact: the
closed cells of one cell from each orbit form a compact set whose translates cover the complex
(`TauCeti.IsCellularAction.exists_isCompact_iUnion_smul_eq`). In a Hausdorff space the converse
holds. A compact set meets only finitely many open cells, and if its translates cover the complex
then every open cell is a translate of one of these
(`TauCeti.IsCellularAction.finite_orbitRelQuotient_of_isCompact`). Neither direction assumes that
the complex is locally finite or finite-dimensional, or that the group acts by continuous maps.

For a CW structure on the whole space this says that a cellular action is cocompact exactly when it
has finitely many orbits of cells (`TauCeti.IsCellularAction.isCocompactAction_iff`). For the
trivial group this is the statement that a Hausdorff CW complex is compact exactly when it has
finitely many cells (`Topology.CWComplex.isCompact_iff_finite`).

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory* (2018), §5.6 (cocompact actions).
* A. Hatcher, *Algebraic Topology*, Appendix, Proposition A.1 (compact sets in CW complexes).
-/

public section

open Set Topology Topology.RelCWComplex
open scoped Pointwise

namespace TauCeti.IsCellularAction

variable {G X : Type*} [TopologicalSpace X] [Group G] [MulAction G X]

section Complex

variable {C : Set X} [CWComplex C] (h : IsCellularAction G C)

/-- If a cellular action has finitely many orbits of cells, the complex is the union of the
translates of a compact set. -/
@[to_additive /-- If a cellular additive action has finitely many orbits of cells, the complex is
the union of the translates of a compact set. -/]
theorem exists_isCompact_iUnion_smul_eq
    (hfin : letI := h.mulAction; Finite (MulAction.orbitRel.Quotient G (Σ n, cell C n))) :
    ∃ K : Set X, IsCompact K ∧ ⋃ g : G, g • K = C := by
  let := h.mulAction
  obtain ⟨K, hK, hKC, hCK⟩ := exists_isCompact_iUnion_subset_iUnion_smul (H := G)
    (U := fun e : Σ n, cell C n ↦ openCell e.1 e.2) (K := fun e ↦ closedCell e.1 e.2)
    (fun e ↦ isCompact_closedCell) fun g e ↦ by
      rw [← h.smul_openCell]
      exact smul_set_mono (openCell_subset_closedCell e.1 e.2)
  rw [iUnion_sigma, CWComplex.iUnion_openCell_eq_complex] at hCK
  rw [iUnion_sigma, CWComplex.union] at hKC
  exact ⟨K, hK, (iUnion_subset fun g ↦ (smul_set_mono hKC).trans (h.smul_set_eq g).subset).antisymm
    hCK⟩

/-- In a Hausdorff space, if the translates of a compact set cover a CW complex on which a group
acts cellularly, then there are finitely many orbits of cells. -/
@[to_additive /-- In a Hausdorff space, if the translates of a compact set cover a CW complex on
which an additive group acts cellularly, then there are finitely many orbits of cells. -/]
theorem finite_orbitRelQuotient_of_isCompact [T2Space X] {K : Set X} (hK : IsCompact K)
    (hCK : C ⊆ ⋃ g : G, g • K) :
    letI := h.mulAction
    Finite (MulAction.orbitRel.Quotient G (Σ n, cell C n)) := by
  let := h.mulAction
  have hfin := finite_setOf_nonempty_inter_openCell_of_isCompact (C := C) hK
  refine finite_univ_iff.1 ((hfin.image (Quotient.mk (MulAction.orbitRel G _))).subset
    fun q _ ↦ ?_)
  obtain ⟨e, rfl⟩ := Quotient.mk_surjective q
  -- A point of the open cell of `e` is `g • k` with `k ∈ K`, and `k` lies in the cell `g⁻¹ • e`.
  obtain ⟨x, hx⟩ := openCell_nonempty e.1 e.2
  obtain ⟨g, k, hk, rfl⟩ := mem_iUnion.1 (hCK (openCell_subset_complex e.1 e.2 hx))
  refine ⟨g⁻¹ • e, ⟨k, hk, ?_⟩, Quotient.sound (MulAction.orbitRel_apply.2 ⟨g⁻¹, rfl⟩)⟩
  simpa only [inv_smul_smul] using h.smul_mem_openCell_smul g⁻¹ hx

/-- **Cocompact cellular actions.** For a cellular action on a CW complex in a Hausdorff space, the
complex is the union of the translates of a compact set exactly when there are finitely many orbits
of cells. -/
@[to_additive /-- **Cocompact cellular additive actions.** For a cellular additive action on a CW
complex in a Hausdorff space, the complex is the union of the translates of a compact set exactly
when there are finitely many orbits of cells. -/]
theorem exists_isCompact_iUnion_smul_eq_iff [T2Space X] :
    (∃ K : Set X, IsCompact K ∧ ⋃ g : G, g • K = C) ↔
      letI := h.mulAction
      Finite (MulAction.orbitRel.Quotient G (Σ n, cell C n)) :=
  ⟨fun ⟨_, hK, hKC⟩ ↦ h.finite_orbitRelQuotient_of_isCompact hK hKC.superset,
    h.exists_isCompact_iUnion_smul_eq⟩

end Complex

variable [CWComplex (univ : Set X)] (h : IsCellularAction G (univ : Set X))

/-- A cellular action with finitely many orbits of cells is cocompact. -/
@[to_additive isCocompactAddAction /-- A cellular additive action with finitely many orbits of cells
is cocompact. -/]
theorem isCocompactAction
    (hfin : letI := h.mulAction
      Finite (MulAction.orbitRel.Quotient G (Σ n, cell (univ : Set X) n))) :
    IsCocompactAction G X :=
  (isCocompactAction_iff_iUnion_smul_eq_univ G X).2 (h.exists_isCompact_iUnion_smul_eq hfin)

/-- **A cellular action on a Hausdorff CW complex is cocompact exactly when it has finitely many
orbits of cells.** The complex need not be locally finite or finite-dimensional. -/
@[to_additive isCocompactAddAction_iff /-- **A cellular additive action on a Hausdorff CW complex is
cocompact exactly when it has finitely many orbits of cells.** The complex need not be locally
finite or finite-dimensional. -/]
theorem isCocompactAction_iff [T2Space X] :
    IsCocompactAction G X ↔
      letI := h.mulAction
      Finite (MulAction.orbitRel.Quotient G (Σ n, cell (univ : Set X) n)) :=
  (isCocompactAction_iff_iUnion_smul_eq_univ G X).trans h.exists_isCompact_iUnion_smul_eq_iff

end TauCeti.IsCellularAction
