/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.CWComplex.Regular
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Regular cell decompositions from families of closed cells

In practice a regular cell decomposition of a space is given by its closed cells and their
boundaries as subsets of the space, and the partial order on the cells is inclusion. This file
builds the structure `TauCeti.RegularCellDecomposition` from such data. A pair of sets `(K, B)` is a
closed `n`-cell with boundary `B`, `TauCeti.IsClosedCell n K B`, if `K` is an embedded closed unit
ball of the Euclidean `n`-space and `B` corresponds to the unit sphere.

Let `(K i, B i)` be a family of closed cells in a Hausdorff space, indexed by a finite type, such
that the sets `K i \ B i` are disjoint and cover the space, up to the inclusion of boundaries, and
every point of `B i` lies in some `K j ⊆ B i`. Then the family is a regular cell decomposition
(`TauCeti.exists_regularCellDecomposition`).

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
  rintro _ ⟨v, rfl⟩
  -- The points `s • v` with `0 ≤ s < 1` belong to the open cell and converge to `v`.
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, s • v.val ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    intro s hs
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (mem_closedBall_zero_iff.1 v.property)
  let g : Icc (0 : ℝ) 1 → X := fun s ↦ f ⟨s.val • v.val, hmem s s.property⟩
  have hg : Continuous g := hfc.comp (by fun_prop)
  have h1 : g ⟨1, right_mem_Icc.2 zero_le_one⟩ = f v :=
    congrArg f (Subtype.ext (one_smul ℝ v.val))
  rw [← h1]
  have hd : Dense {s : Icc (0 : ℝ) 1 | s < 1} := by
    have : closure (Iio (1 : Icc (0 : ℝ) 1)) = Iic 1 :=
      closure_Iio' ⟨0, zero_lt_one⟩
    exact dense_iff_closure_eq.2 (this.trans (eq_univ_of_forall fun s ↦ s.property.2))
  refine hd.induction (P := fun s ↦ g s ∈ T) (fun s (hs : s < 1) ↦ hsub ⟨mem_range_self _, ?_⟩)
    (hT.preimage hg) _
  rw [hf.mem_set_image]
  refine ne_of_lt ?_
  rw [norm_smul, Real.norm_of_nonneg s.property.1]
  exact (mul_le_of_le_one_right s.property.1 (mem_closedBall_zero_iff.1 v.property)).trans_lt hs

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
