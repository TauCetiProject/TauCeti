/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.CWComplex.Regular.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Regular cell decompositions from families of closed cells

In practice a regular cell decomposition of a space is given by its closed cells and their
boundaries as subsets of the space, and the partial order on the cells is inclusion. This file
builds the structure `TauCeti.RegularCellDecomposition` from such data. A pair of sets `(K, B)` is a
closed `n`-cell with boundary `B`, `TauCeti.IsClosedCell n K B`, if `K` is an embedded closed unit
ball of the Euclidean `n`-space and `B` corresponds to the unit sphere.

Let `(K i, B i)` be a family of closed cells in a Hausdorff space such that the sets `K i \ B i` are
disjoint, the sets `K i` cover the space, and every point of `B i` lies in some `K j ⊆ B i`. Then
the family is a regular cell decomposition (`TauCeti.exists_regularCellDecomposition`).

## Main definitions

* `TauCeti.IsClosedCell`: closed cells with a given boundary.

## Main results

* `TauCeti.exists_regularCellDecomposition`: the regular cell decomposition with given cells.
-/

public section

open Function Metric Set

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- The set `K` is a **closed `n`-cell with boundary `B`**: the image of the closed unit ball of the
Euclidean `n`-space under a continuous injective map that carries the unit sphere onto `B`. -/
def IsClosedCell (n : ℕ) (K B : Set X) : Prop :=
  ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → X,
    Continuous f ∧ Injective f ∧ range f = K ∧ f '' {v | ‖v.val‖ = 1} = B

/-- The definition of a closed cell, as an equivalence. -/
theorem isClosedCell_iff {n : ℕ} {K B : Set X} :
    IsClosedCell n K B ↔ ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → X,
      Continuous f ∧ Injective f ∧ range f = K ∧ f '' {v | ‖v.val‖ = 1} = B :=
  Iff.rfl

namespace IsClosedCell

variable {n : ℕ} {K B : Set X}

/-- A point is a closed `0`-cell with empty boundary. -/
theorem singleton (x : X) : IsClosedCell 0 {x} ∅ := by
  refine ⟨fun _ ↦ x, continuous_const, fun v w _ ↦ Subtype.ext (Subsingleton.elim _ _), ?_, ?_⟩
  · have : Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
      ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
    exact range_const
  · refine image_eq_empty.2 (eq_empty_of_forall_notMem fun v (hv : ‖v.val‖ = 1) ↦ ?_)
    rw [Subsingleton.elim v.val 0, norm_zero] at hv
    exact zero_ne_one hv

/-- The boundary of a closed cell lies in the cell. -/
theorem boundary_subset (h : IsClosedCell n K B) : B ⊆ K := by
  obtain ⟨f, -, -, rfl, rfl⟩ := h
  exact image_subset_range _ _

/-- A closed cell is compact. -/
theorem isCompact (h : IsClosedCell n K B) : IsCompact K := by
  obtain ⟨f, hf, -, rfl, -⟩ := h
  exact isCompact_range hf

/-- A closed cell in a Hausdorff space is closed. -/
theorem isClosed [T2Space X] (h : IsClosedCell n K B) : IsClosed K :=
  h.isCompact.isClosed

/-- The boundary of a closed cell in a Hausdorff space is closed. -/
theorem isClosed_boundary [T2Space X] (h : IsClosedCell n K B) : IsClosed B := by
  obtain ⟨f, hf, -, -, rfl⟩ := h
  have hc : IsClosed {v : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 | ‖v.val‖ = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  exact (hc.isCompact.image hf).isClosed

/-- A closed cell has points outside its boundary. -/
theorem sdiff_nonempty (h : IsClosedCell n K B) : (K \ B).Nonempty := by
  obtain ⟨f, -, hf, rfl, rfl⟩ := h
  refine ⟨f ⟨0, mem_closedBall_self zero_le_one⟩, mem_range_self _, ?_⟩
  rw [hf.mem_set_image]
  simp

/-- A closed cell lies in every closed set that contains the cell without its boundary. -/
theorem subset_of_sdiff_subset (h : IsClosedCell n K B) {T : Set X} (hT : IsClosed T)
    (hsub : K \ B ⊆ T) : K ⊆ T := by
  obtain ⟨f, hfc, hf, rfl, rfl⟩ := h
  -- The open unit ball is dense in the closed one.
  have hd : closure {v : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 | ‖v.val‖ < 1} = univ := by
    refine eq_univ_of_forall fun v ↦ closure_subtype.2 ?_
    have himg : Subtype.val '' {v : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 | ‖v.val‖ < 1} =
        ball 0 1 := by
      ext w
      simpa using le_of_lt
    rw [himg, closure_ball 0 one_ne_zero]
    exact v.property
  rw [← image_univ, ← hd]
  refine (image_closure_subset_closure_image hfc).trans (closure_minimal ?_ hT)
  rintro _ ⟨v, hv, rfl⟩
  exact hsub ⟨mem_range_self v, fun hv' ↦ hv.ne (hf.mem_set_image.1 hv')⟩

end IsClosedCell

/-- **Regular cell decompositions from closed cells.** Let `K i` be closed cells with boundaries
`B i` in a Hausdorff space `X`, for `i` in a type `ι`. Suppose that the sets `K i \ B i` are
disjoint, that every point of `B i` lies in some `K j ⊆ B i`, and that the sets `K i` cover `X`.
Then the closed cells `K i`, ordered by inclusion, form a regular cell decomposition of `X`. A cell
that is smaller than another one lies in the boundary of the latter. -/
theorem exists_regularCellDecomposition [T2Space X] {ι : Type*} {n : ι → ℕ} {K B : ι → Set X}
    (hK : ∀ i, IsClosedCell (n i) (K i) (B i))
    (hdisj : Pairwise fun i j ↦ Disjoint (K i \ B i) (K j \ B j))
    (hB : ∀ i, ∀ x ∈ B i, ∃ j, x ∈ K j ∧ K j ⊆ B i) (hcov : ⋃ i, K i = univ) :
    ∃ (_ : PartialOrder ι)
      (D : RegularCellDecomposition ι (fun i ↦ EuclideanSpace ℝ (Fin (n i))) X),
      (∀ i j, i ≤ j ↔ K i ⊆ K j) ∧ (∀ i j, i < j → K i ⊆ B j) ∧ ∀ i, D.closedCell i = K i := by
  -- A cell that lies in another one lies in its boundary.
  have hlt : ∀ i j, i ≠ j → K i ⊆ K j → K i ⊆ B j := fun i j hij hsub ↦
    (hK i).subset_of_sdiff_subset (hK j).isClosed_boundary fun x hx ↦
      by_contra fun hxB ↦ disjoint_left.1 (hdisj hij) hx ⟨hsub hx.1, hxB⟩
  have hinj : Injective K := by
    intro i j hij
    by_contra hne
    obtain ⟨x, hx, hxB⟩ := (hK j).sdiff_nonempty
    exact hxB (hlt i j hne hij.subset (hij.symm.subset hx))
  choose f hfc hfi hfr hfs using hK
  let _ : PartialOrder ι := PartialOrder.lift K hinj
  have hle : ∀ i j, i ≤ j ↔ K i ⊆ K j := fun _ _ ↦ Iff.rfl
  have hopen : ∀ i, f i '' {v | ‖v.val‖ < 1} = K i \ B i := by
    intro i
    rw [← hfr i, ← hfs i, ← image_univ, ← image_sdiff (hfi i)]
    refine congrArg (f i '' ·) (ext fun v ↦ ?_)
    have hv : ‖v.val‖ ≤ 1 := mem_closedBall_zero_iff.1 v.property
    simp [lt_iff_le_and_ne, hv]
  refine ⟨inferInstance, ⟨f, hfc, hfi, fun i j hij ↦ ?_, fun i ↦ ?_, ?_⟩, hle,
    fun i j hij ↦ hlt i j hij.ne ((hle i j).1 hij.le), fun i ↦ ?_⟩
  · simp only [hopen]
    exact hdisj hij
  · rw [hfs]
    refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun j hj ↦ ?_)
    · obtain ⟨j, hxj, hj⟩ := hB i x hx
      have hji : j ≤ i := (hle j i).2 (hj.trans (hfs i ▸ hfr i ▸ image_subset_range _ _))
      refine mem_iUnion₂.2 ⟨j, hji.lt_of_ne ?_, (hfr j).symm ▸ hxj⟩
      rintro rfl
      -- The centre of a cell is not in its boundary.
      have h0 : f j ⟨0, mem_closedBall_self zero_le_one⟩ ∈ B j := hj (hfr j ▸ mem_range_self _)
      rw [← hfs, (hfi j).mem_set_image] at h0
      simp at h0
    · exact hfr j ▸ hlt j i hj.ne ((hle j i).1 hj.le)
  · simpa only [hfr] using hcov
  · ext x
    rw [RegularCellDecomposition.mem_closedCell_iff, ← hfr i, mem_range]

end TauCeti
