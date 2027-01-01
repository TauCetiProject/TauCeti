/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import TauCeti.Topology.CWComplex.Regular.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Regular cell decompositions from families of closed cells

In practice a regular cell decomposition of a space is given by its closed cells and their
boundaries as subsets of the space, and the partial order on the cells is inclusion. This file
builds the structure `TauCeti.RegularCellDecomposition` from such data. A set `K`
is a closed cell with boundary `B`, `TauCeti.IsClosedCell E K B`, if `K` is the image of the closed
unit ball of the real normed space `E` under a continuous injective map and `B` is the image of the
unit sphere. The map is an embedding when `E` is proper and the space is Hausdorff.

Let `(K i, B i)` be a family of closed cells modelled on finite-dimensional spaces, in a
Hausdorff space, such that the sets `K i \ B i` are disjoint, the sets `K i` cover the space, and
every point of `B i` lies in some `K j ⊆ B i`. Then the family is a regular cell decomposition
(`TauCeti.exists_regularCellDecomposition`).

## Main definitions

* `TauCeti.IsClosedCell E`: closed cells with a given boundary, modelled on the unit ball of `E`.

## Main results

* `TauCeti.exists_regularCellDecomposition`: the regular cell decomposition with given cells.
* `TauCeti.exists_regularCellDecomposition_of_iUnion_eq`: the same for a subspace that is the union
  of given cells.
-/

public section

open Function Metric Set

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E]

variable (E) in
/-- The set `K` is a **closed cell with boundary `B`**, modelled on the normed space `E`: the
image of the closed unit ball of `E` under a continuous injective map that carries the unit sphere
onto `B`. If `E` has dimension `n`, this is a closed `n`-cell. -/
def IsClosedCell (K B : Set X) : Prop :=
  ∃ f : closedBall (0 : E) 1 → X,
    Continuous f ∧ Injective f ∧ range f = K ∧ f '' {v | ‖v.val‖ = 1} = B

/-- The definition of a closed cell, as an equivalence. -/
theorem isClosedCell_iff {K B : Set X} :
    IsClosedCell E K B ↔ ∃ f : closedBall (0 : E) 1 → X,
      Continuous f ∧ Injective f ∧ range f = K ∧ f '' {v | ‖v.val‖ = 1} = B :=
  Iff.rfl

variable (E) in
/-- A point is a closed cell with empty boundary, modelled on the zero space. -/
theorem isClosedCell_singleton [Subsingleton E] (x : X) : IsClosedCell E {x} ∅ := by
  refine ⟨fun _ ↦ x, continuous_const, fun v w _ ↦ Subtype.ext (Subsingleton.elim _ _), ?_, ?_⟩
  · have : Nonempty (closedBall (0 : E) 1) :=
      ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
    exact range_const
  · refine image_eq_empty.2 (eq_empty_of_forall_notMem fun v (hv : ‖v.val‖ = 1) ↦ ?_)
    rw [Subsingleton.elim v.val 0, norm_zero] at hv
    exact zero_ne_one hv

namespace IsClosedCell

variable {K B : Set X}

/-- The model space of a closed cell can be replaced by a linearly isometric one. -/
theorem of_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ E]
    [NormedSpace ℝ F] (h : IsClosedCell E K B) (L : F ≃ₗᵢ[ℝ] E) : IsClosedCell F K B := by
  obtain ⟨f, hf, hfi, rfl, rfl⟩ := h
  let g : closedBall (0 : F) 1 → closedBall (0 : E) 1 := fun v ↦ ⟨L v, mem_closedBall_zero_iff.2 <|
    (L.norm_map v).trans_le (mem_closedBall_zero_iff.1 v.property)⟩
  have hg : Surjective g := fun w ↦
    ⟨⟨L.symm w, mem_closedBall_zero_iff.2 <| (L.symm.norm_map w).trans_le
      (mem_closedBall_zero_iff.1 w.property)⟩, Subtype.ext (L.apply_symm_apply _)⟩
  have hs : {v : closedBall (0 : F) 1 | ‖v.val‖ = 1} = g ⁻¹' {w | ‖w.val‖ = 1} := by
    ext v
    simp [g]
  refine ⟨f ∘ g, hf.comp (by fun_prop), hfi.comp fun v w hvw ↦
    Subtype.ext (L.injective (congrArg Subtype.val hvw)), hg.range_comp f, ?_⟩
  rw [image_comp, hs, image_preimage_eq _ hg]

/-- The boundary of a closed cell lies in the cell. -/
theorem boundary_subset (h : IsClosedCell E K B) : B ⊆ K := by
  obtain ⟨f, -, -, rfl, rfl⟩ := h
  exact image_subset_range _ _

/-- A closed cell modelled on a finite-dimensional space is compact. -/
theorem isCompact [ProperSpace E] (h : IsClosedCell E K B) : IsCompact K := by
  obtain ⟨f, hf, -, rfl, -⟩ := h
  exact isCompact_range hf

/-- A closed cell modelled on a finite-dimensional space, in a Hausdorff space, is closed. -/
theorem isClosed [ProperSpace E] [T2Space X] (h : IsClosedCell E K B) : IsClosed K :=
  h.isCompact.isClosed

/-- The boundary of a closed cell modelled on a finite-dimensional space, in a Hausdorff space, is
closed. -/
theorem isClosed_boundary [ProperSpace E] [T2Space X] (h : IsClosedCell E K B) :
    IsClosed B := by
  obtain ⟨f, hf, -, -, rfl⟩ := h
  have hc : IsClosed {v : closedBall (0 : E) 1 | ‖v.val‖ = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  exact (hc.isCompact.image hf).isClosed

/-- A closed cell has points outside its boundary. -/
theorem sdiff_nonempty (h : IsClosedCell E K B) : (K \ B).Nonempty := by
  obtain ⟨f, -, hf, rfl, rfl⟩ := h
  refine ⟨f ⟨0, mem_closedBall_self zero_le_one⟩, mem_range_self _, ?_⟩
  rw [hf.mem_set_image]
  simp

/-- A closed cell lies in every closed set that contains the cell without its boundary. -/
theorem subset_of_sdiff_subset [NormedSpace ℝ E] (h : IsClosedCell E K B) {T : Set X}
    (hT : IsClosed T) (hsub : K \ B ⊆ T) : K ⊆ T := by
  obtain ⟨f, hfc, hf, rfl, rfl⟩ := h
  -- The open unit ball is dense in the closed one.
  have hd : closure {v : closedBall (0 : E) 1 | ‖v.val‖ < 1} = univ := by
    refine eq_univ_of_forall fun v ↦ closure_subtype.2 ?_
    have himg : Subtype.val '' {v : closedBall (0 : E) 1 | ‖v.val‖ < 1} = ball 0 1 := by
      ext w
      simpa using le_of_lt
    rw [himg, closure_ball 0 one_ne_zero]
    exact v.property
  rw [← image_univ, ← hd]
  refine (image_closure_subset_closure_image hfc).trans (closure_minimal ?_ hT)
  rintro _ ⟨v, hv, rfl⟩
  exact hsub ⟨mem_range_self v, fun hv' ↦ hv.ne (hf.mem_set_image.1 hv')⟩

end IsClosedCell

/-- A closed cell of `X` that lies in `D` is a closed cell of the subspace `D`. -/
theorem IsClosedCell.preimage_subtypeVal {K B D : Set X} (h : IsClosedCell E K B) (hK : K ⊆ D) :
    IsClosedCell E (Subtype.val ⁻¹' K : Set D) (Subtype.val ⁻¹' B) := by
  obtain ⟨f, hf, hfi, rfl, rfl⟩ := h
  refine ⟨fun v ↦ ⟨f v, hK (mem_range_self v)⟩, hf.subtype_mk _,
    fun v w hvw ↦ hfi (congrArg Subtype.val hvw), ?_, ?_⟩
  · ext x
    simp [Subtype.ext_iff]
  · ext x
    simp [Subtype.ext_iff]

/-- **Regular cell decompositions from closed cells.** Let `K i` be closed cells with boundaries
`B i` in a Hausdorff space `X`, for `i` in a type `ι`, modelled on finite-dimensional spaces `E i`.
Suppose that the sets `K i \ B i` are disjoint, that every point of `B i` lies in some `K j ⊆ B i`,
and that the sets `K i` cover `X`. Then the closed cells `K i`, ordered by inclusion, form a regular
cell decomposition of `X`. A cell that is smaller than another one lies in its boundary. -/
theorem exists_regularCellDecomposition [T2Space X] {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, ProperSpace (E i)]
    {K B : ι → Set X}
    (hK : ∀ i, IsClosedCell (E i) (K i) (B i))
    (hdisj : Pairwise fun i j ↦ Disjoint (K i \ B i) (K j \ B j))
    (hB : ∀ i, ∀ x ∈ B i, ∃ j, x ∈ K j ∧ K j ⊆ B i) (hcov : ⋃ i, K i = univ) :
    ∃ (_ : PartialOrder ι) (D : RegularCellDecomposition ι E X),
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

/-- **Regular cell decompositions of subspaces from closed cells.** This is
`TauCeti.exists_regularCellDecomposition` for closed cells in a Hausdorff space `X` whose union is
the subset `D`: they form a regular cell decomposition of `D`. -/
theorem exists_regularCellDecomposition_of_iUnion_eq [T2Space X] {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, ProperSpace (E i)]
    {K B : ι → Set X} {D : Set X}
    (hK : ∀ i, IsClosedCell (E i) (K i) (B i))
    (hdisj : Pairwise fun i j ↦ Disjoint (K i \ B i) (K j \ B j))
    (hB : ∀ i, ∀ x ∈ B i, ∃ j, x ∈ K j ∧ K j ⊆ B i) (hcov : ⋃ i, K i = D) :
    ∃ (_ : PartialOrder ι) (C : RegularCellDecomposition ι E D),
      (∀ i j, i ≤ j ↔ K i ⊆ K j) ∧ (∀ i j, i < j → K i ⊆ B j) ∧
        ∀ i, C.closedCell i = Subtype.val ⁻¹' K i := by
  have hKD : ∀ i, K i ⊆ D := fun i ↦ hcov ▸ subset_iUnion K i
  have hsub {i : ι} {T : Set X} : (Subtype.val ⁻¹' K i : Set D) ⊆ Subtype.val ⁻¹' T ↔ K i ⊆ T :=
    ⟨fun h x hx ↦ h (a := ⟨x, hKD i hx⟩) hx, fun h _ hx ↦ h hx⟩
  obtain ⟨hι, C, hle, hlt, hC⟩ := exists_regularCellDecomposition (X := D)
    (fun i ↦ (hK i).preimage_subtypeVal (hKD i)) (fun i j hij ↦ (hdisj hij).preimage Subtype.val)
    (fun i x hx ↦ (hB i x hx).imp fun j hj ↦ ⟨hj.1, fun y hy ↦ hj.2 hy⟩)
    (by rw [← preimage_iUnion, hcov, Subtype.coe_preimage_self])
  exact ⟨hι, C, fun i j ↦ (hle i j).trans hsub,
    fun i j hij ↦ hsub.1 (hlt i j hij), hC⟩

end TauCeti
