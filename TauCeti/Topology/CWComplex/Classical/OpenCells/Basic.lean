/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.PartialHomeomorph.Basic
public import TauCeti.Analysis.Normed.Module.Ball.Retraction
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The open cells lying between two consecutive skeleta

The points of a relative CW complex that lie in the `n`-skeleton but not in the `(n-1)`-skeleton
are exactly the points of the open `n`-cells.  This file shows that they form a topological
disjoint union of open unit balls, one for each `n`-cell.

The characteristic map of a cell is, by the definition of a relative CW complex, a bijection of
the open unit ball onto the open cell whose inverse is continuous, hence a homeomorphism onto the
open cell.  The individual open cells are moreover *open* in the difference of the two skeleta:
the complement of one of them there is cut out by the closed set obtained by adjoining all the
remaining closed `n`-cells to the `(n-1)`-skeleton.  Being open, pairwise disjoint and covering,
the open `n`-cells split that difference as a topological sum.

An open cell is in general not open in the complex itself; openness here is relative to the
difference of the two skeleta.

## Main results

* `TauCeti.openCellHomeomorph`: the characteristic map of a cell is a homeomorphism from the open
  unit ball onto the open cell.
* `TauCeti.contractibleSpace_openCell_inter`: the nonempty part of an open cell corresponding to a
  convex set under the characteristic map is contractible.
* `TauCeti.isClosed_skeletonLT_union_iUnion_closedCell`: adjoining any family of closed `n`-cells
  to the `(n-1)`-skeleton gives a closed set.
* `TauCeti.notMem_skeletonLT_union_of_mem_openCell`: a point of an open `n`-cell lies outside the
  closed set obtained by adjoining all the other closed `n`-cells to the `(n-1)`-skeleton.
* `TauCeti.skeletonLT_succ_diff_skeletonLT`: the difference of two consecutive skeleta is the
  union of the open cells of the top dimension.
* `TauCeti.notMem_skeletonLT_of_mem_openCell`: a point of an open `n`-cell lies outside the
  `(n-1)`-skeleton.
* `TauCeti.disjoint_closedCell_openCell_of_ne`: a closed cell of dimension at most `n` other than
  a given `n`-cell misses its open cell.
* `TauCeti.isOpen_preimage_val_openCell`: each open `n`-cell is open in that union, and more
  generally in every subset of the `n`-skeleton.
* `TauCeti.isOpen_inter_preimage_openCell`: the preimage of an open `n`-cell under a continuous map
  of an open set into the `n`-skeleton is open.
* `TauCeti.continuousOn_map_symm_comp`, `TauCeti.injOn_map_symm_comp`: reading a continuous or
  injective map through the inverse of a characteristic map keeps it continuous or injective.
* `TauCeti.cellRetractMap`: the characteristic map of a cell precomposed with the radial
  retraction onto the closed unit ball, a continuous map on all of `Fin n → ℝ`.
* `TauCeti.openCellChart`: the inverse of the characteristic map of an `n`-cell, as a chart of the
  `n`-skeleton with source the open cell and target the open unit ball.
* `TauCeti.iUnionOpenCellHomeomorph`: that union is homeomorphic to the disjoint union of one
  open unit ball for each cell of the top dimension.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Chapter 0 and the Appendix "Topology of Cell Complexes".
-/

public section

open Metric Set Topology Topology.RelCWComplex

universe u

namespace TauCeti

variable {X : Type u} [TopologicalSpace X] {C D : Set X} [RelCWComplex C D] (n : ℕ)

/-- The target of a characteristic map is the corresponding open cell. -/
@[simp]
lemma target_map_eq_openCell (i : cell C n) : (map n i).target = openCell (C := C) n i := by
  rw [← PartialEquiv.image_source_eq_target, source_eq]
  -- The open cell is by definition the image of the open unit ball.
  rfl

/-- The inverse of a characteristic map sends a point of the open cell into the open unit ball. -/
lemma map_symm_mem_ball {i : cell C n} {x : X} (hx : x ∈ openCell (C := C) n i) :
    (map n i).symm x ∈ ball (0 : Fin n → ℝ) 1 := by
  rw [← source_eq n i]
  exact (map n i).map_target (by rwa [target_map_eq_openCell])

/-- A characteristic map undoes its inverse on the open cell. -/
lemma map_map_symm {i : cell C n} {x : X} (hx : x ∈ openCell (C := C) n i) :
    map n i ((map n i).symm x) = x :=
  (map n i).right_inv (by rwa [target_map_eq_openCell])

/-- The inverse of a characteristic map sends a point of the open cell other than its centre to
a nonzero vector. -/
lemma map_symm_ne_zero {i : cell C n} {x : X} (hx : x ∈ openCell (C := C) n i)
    (hb : x ≠ map n i 0) : (map n i).symm x ≠ 0 :=
  fun h ↦ hb (by rw [← map_map_symm n hx, h])

/-- Where a continuous map `φ` takes values in an open cell, it stays continuous when read through
the inverse of the characteristic map. -/
lemma continuousOn_map_symm_comp {M : Type*} [TopologicalSpace M] {φ : M → X} {W : Set M}
    (hφ : ContinuousOn φ W) (i : cell C n) :
    ContinuousOn ((map n i).symm ∘ φ) (W ∩ φ ⁻¹' openCell n i) :=
  (continuousOn_symm n i).comp (hφ.mono inter_subset_left) fun _ hy ↦ by
    rw [target_map_eq_openCell]
    exact hy.2

/-- Where an injective map `φ` takes values in an open cell, it stays injective when read through
the inverse of the characteristic map. -/
lemma injOn_map_symm_comp {M : Type*} {φ : M → X} {W : Set M} (hφ : InjOn φ W) (i : cell C n) :
    InjOn ((map n i).symm ∘ φ) (W ∩ φ ⁻¹' openCell n i) := fun y hy z hz h ↦
  hφ hy.1 hz.1 <| by
    rw [← map_map_symm n hy.2, ← map_map_symm n hz.2]
    exact congrArg (map n i) h

/-- **The characteristic map of a cell is a homeomorphism from the open unit ball onto the open
cell.**  Its forward and inverse maps are described by `TauCeti.openCellHomeomorph_apply` and
`TauCeti.openCellHomeomorph_symm_apply`. -/
def openCellHomeomorph (i : cell C n) : ball (0 : Fin n → ℝ) 1 ≃ₜ (openCell (C := C) n i) :=
  -- Restrict the characteristic partial homeomorphism to its source and target.
  (Homeomorph.setCongr (source_eq n i).symm).trans <|
    (PartialHomeomorph.mk (map n i)
        (source_eq n i ▸ (continuousOn n i).mono ball_subset_closedBall)
        (continuousOn_symm n i)).toHomeomorphSourceTarget.trans
      (Homeomorph.setCongr (target_map_eq_openCell n i))

/-- The homeomorphism onto an open cell is the characteristic map. -/
@[simp]
lemma openCellHomeomorph_apply (i : cell C n) (y : ball (0 : Fin n → ℝ) 1) :
    (openCellHomeomorph n i y : X) = map n i y := (rfl)

/-- The inverse of the homeomorphism onto an open cell is the inverse of the characteristic
map. -/
@[simp]
lemma openCellHomeomorph_symm_apply (i : cell C n) (x : (openCell (C := C) n i)) :
    ((openCellHomeomorph n i).symm x : Fin n → ℝ) = (map n i).symm x := (rfl)

variable {n} in
/-- The part of an open cell which corresponds to a convex set under the characteristic map is
contractible if it is nonempty. -/
lemma contractibleSpace_openCell_inter (i : cell C n) {A : Set (Fin n → ℝ)}
    (hA : Convex ℝ A) (hne : (openCell n i ∩ (map n i).symm ⁻¹' A).Nonempty) :
    ContractibleSpace ↥(openCell n i ∩ (map n i).symm ⁻¹' A) := by
  -- The characteristic map embeds the convex set `A ∩ ball 0 1` onto this subset.
  have hemb : IsEmbedding fun y : ↥(A ∩ ball (0 : Fin n → ℝ) 1) ↦ map n i y := by
    simpa only [Function.comp_def, openCellHomeomorph_apply, coe_inclusion] using
      IsEmbedding.subtypeVal.comp ((openCellHomeomorph n i).isEmbedding.comp
        (IsEmbedding.inclusion inter_subset_right))
  have hrange : (range fun y : ↥(A ∩ ball (0 : Fin n → ℝ) 1) ↦ map n i y) =
      openCell n i ∩ (map n i).symm ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨⟨y, y.property.2, rfl⟩, by
        rw [mem_preimage, (map n i).left_inv (by rw [source_eq]; exact y.property.2)]
        exact y.property.1⟩
    · rintro ⟨hx, hxA⟩
      exact ⟨⟨(map n i).symm x, hxA, map_symm_mem_ball n hx⟩, map_map_symm n hx⟩
  have hAne : (A ∩ ball (0 : Fin n → ℝ) 1).Nonempty :=
    let ⟨x, hx, hxA⟩ := hne
    ⟨(map n i).symm x, hxA, map_symm_mem_ball n hx⟩
  have := (hA.inter (convex_ball 0 1)).contractibleSpace hAne
  exact (hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)).symm.contractibleSpace

/-- The characteristic map of an `n`-cell `i`, precomposed with the radial retraction of
`Fin n → ℝ` onto the closed unit ball: a continuous map on all of `Fin n → ℝ` that agrees with the
characteristic map on the closed unit ball (`TauCeti.cellRetractMap_of_mem`). -/
noncomputable def cellRetractMap (i : cell C n) : C(Fin n → ℝ, X) :=
  ⟨fun y ↦ map n i (radialRetraction 1 y), (continuousOn n i).comp_continuous
    (lipschitzWith_radialRetraction zero_le_one).continuous
    fun y ↦ radialRetraction_mem_closedBall zero_le_one y⟩

/-- The retracted characteristic map is the characteristic map after the radial retraction. -/
@[simp]
lemma cellRetractMap_apply (i : cell C n) (y : Fin n → ℝ) :
    cellRetractMap n i y = map n i (radialRetraction 1 y) :=
  (rfl)

/-- On the closed unit ball, the retracted characteristic map is the characteristic map. -/
lemma cellRetractMap_of_mem (i : cell C n) {y : Fin n → ℝ} (hy : y ∈ closedBall 0 1) :
    cellRetractMap n i y = map n i y := by
  rw [cellRetractMap_apply, radialRetraction_of_norm_le (mem_closedBall_zero_iff.1 hy)]

variable [T2Space X]

/-- A point of an open `n`-cell does not lie in the `(n-1)`-skeleton. -/
lemma notMem_skeletonLT_of_mem_openCell {i : cell C n} {x : X} (hx : x ∈ openCell n i) :
    x ∉ (skeletonLT C (n : ℕ∞) : Set X) :=
  (disjoint_skeletonLT_openCell (le_refl (n : ℕ∞))).notMem_of_mem_right hx

omit [T2Space X] in
/-- A closed `m`-cell other than the `n`-cell `j` misses the open cell of `j` when `m ≤ n`: its
frontier lies in the base and in open cells of lower dimension, and its open cell is a different
open cell. -/
lemma disjoint_closedCell_openCell_of_ne {m : ℕ} (hm : m ≤ n) {i : cell C m} {j : cell C n}
    (hij : (⟨m, i⟩ : Σ n, cell C n) ≠ ⟨n, j⟩) : Disjoint (closedCell m i) (openCell n j) := by
  rw [← cellFrontier_union_openCell_eq_closedCell, disjoint_union_left]
  exact ⟨disjoint_cellFrontier_openCell hm, disjoint_openCell_of_ne hij⟩

/-- Adjoining any family of closed `n`-cells to the `(n-1)`-skeleton gives a closed set.  Taking
the family of all `n`-cells gives the `n`-skeleton; the point of the general statement is that
omitting some of the cells costs nothing. -/
lemma isClosed_skeletonLT_union_iUnion_closedCell (J : Set (cell C n)) :
    IsClosed ((skeletonLT C (n : ℕ∞) : Set X) ∪ ⋃ j ∈ J, closedCell n j) := by
  set A := (skeletonLT C (n : ℕ∞) : Set X) ∪ ⋃ j ∈ J, closedCell n j with hA
  have hsucc : A ⊆ (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) := by
    refine union_subset (skeletonLT_mono (mod_cast n.le_succ)) (iUnion₂_subset fun j _ ↦ ?_)
    exact_mod_cast closedCell_subset_skeletonLT n j
  refine isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell
    (hsucc.trans (skeletonLT C _).subset_complex) ?_ fun m _ j ↦ ?_
  · rw [inter_eq_right.2 ((skeletonLT C (n : ℕ∞)).base_subset.trans subset_union_left)]
    exact isClosedBase C
  rcases lt_trichotomy m n with hm | rfl | hm
  -- A closed cell of lower dimension lies in the `(n-1)`-skeleton, hence in the set.
  · refine Or.inr ?_
    rw [inter_eq_right.2 (subset_union_left.trans' ((closedCell_subset_skeletonLT m j).trans
      (skeletonLT_mono (mod_cast hm))))]
    exact isClosed_closedCell
  · by_cases hj : j ∈ J
    -- An adjoined closed cell lies in the set.
    · refine Or.inr ?_
      rw [inter_eq_right.2 (subset_union_right.trans' (subset_iUnion₂ j hj))]
      exact isClosed_closedCell
    -- An omitted open cell of dimension `n` misses the skeleton, the frontiers of the adjoined
    -- cells and the adjoined open cells.
    refine Or.inl ?_
    rw [hA, disjoint_union_left]
    refine ⟨disjoint_skeletonLT_openCell le_rfl, disjoint_iUnion₂_left.2 fun k hk ↦ ?_⟩
    rw [← cellFrontier_union_openCell_eq_closedCell, disjoint_union_left]
    exact ⟨(disjoint_skeletonLT_openCell (le_refl (m : ℕ∞))).mono_left
        (cellFrontier_subset_skeletonLT m k),
      disjoint_openCell_of_ne fun hh ↦ hj (eq_of_heq (Sigma.mk.inj_iff.1 hh).2 ▸ hk)⟩
  -- An open cell of higher dimension misses the whole `n`-skeleton.
  · exact Or.inl ((disjoint_skeletonLT_openCell (mod_cast hm)).mono_left hsucc)

/-- A point of an open `n`-cell lies outside the `(n-1)`-skeleton and every other closed
`n`-cell. -/
lemma notMem_skeletonLT_union_of_mem_openCell {i : cell C n} {x : X} (hx : x ∈ openCell n i) :
    x ∉ (skeletonLT C (n : ℕ∞) : Set X) ∪ ⋃ j ∈ ({i}ᶜ : Set (cell C n)), closedCell n j := by
  rintro (hx' | hx')
  · exact notMem_skeletonLT_of_mem_openCell n hx hx'
  · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx'
    exact (disjoint_closedCell_openCell_of_ne n le_rfl fun h ↦
      hj (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).notMem_of_mem_left hxj hx

/-- **The difference of two consecutive skeleta is the union of the open cells of the top
dimension.** -/
lemma skeletonLT_succ_diff_skeletonLT :
    (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) \ skeletonLT C (n : ℕ∞) =
      ⋃ i : cell C n, openCell (C := C) n i := by
  have hunion : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) =
      (skeletonLT C (n : ℕ∞) : Set X) ∪ ⋃ i : cell C n, openCell (C := C) n i := by
    -- Read both skeleta as the base together with all open cells of lower dimension.
    rw [← iUnion_openCell_eq_skeletonLT, ← iUnion_openCell_eq_skeletonLT, union_assoc]
    congr 1
    simp_rw [Nat.cast_lt]
    exact biUnion_lt_succ _ n
  rw [hunion, union_sdiff_cancel_left]
  exact (disjoint_iUnion_right.2 fun _ ↦ disjoint_skeletonLT_openCell le_rfl).le_bot

/-- A point of `skeletonLT C (n + 1)` that lies in no open `n`-cell lies in `skeletonLT C n`. -/
lemma mem_skeletonLT_of_forall_notMem_openCell {x : X}
    (hx : x ∈ (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X))
    (h : ∀ j : cell C n, x ∉ openCell (C := C) n j) : x ∈ (skeletonLT C (n : ℕ∞) : Set X) := by
  by_contra hxn
  -- Otherwise the point lies in the difference of the two skeleta, hence in an open `n`-cell.
  have hmem : x ∈ ⋃ j : cell C n, openCell (C := C) n j := by
    rw [← skeletonLT_succ_diff_skeletonLT n]
    exact mem_sdiff_of_mem hx hxn
  obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
  exact h j hj

/-- Each open `n`-cell is open in every subset of the `n`-skeleton `skeletonLT C (n + 1)`, for
instance in the `n`-skeleton itself or in the union of all open `n`-cells: its trace there is the
complement of the closed set obtained by adjoining the remaining closed `n`-cells to the
`(n-1)`-skeleton. -/
lemma isOpen_preimage_val_openCell {S : Set X}
    (hS : S ⊆ (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) (i : cell C n) :
    IsOpen (Subtype.val ⁻¹' openCell (C := C) n i : Set S) := by
  have hcompl : (Subtype.val ⁻¹' openCell (C := C) n i : Set S) =
      (Subtype.val ⁻¹' ((skeletonLT C (n : ℕ∞) : Set X) ∪
        ⋃ j ∈ ({i}ᶜ : Set (cell C n)), closedCell n j))ᶜ := by
    ext x
    refine ⟨notMem_skeletonLT_union_of_mem_openCell n, fun hx ↦ ?_⟩
    simp only [mem_preimage, mem_compl_iff, mem_union, not_or, not_exists, mem_iUnion] at hx
    obtain ⟨hxn, h⟩ := hx
    -- A point of the `n`-skeleton outside the `(n-1)`-skeleton lies in some open `n`-cell, and
    -- the open cells other than `i` lie in the excluded closed cells.
    by_contra hxi
    refine hxn (mem_skeletonLT_of_forall_notMem_openCell n (hS x.property) fun k hk ↦ ?_)
    by_cases hki : k = i
    · exact hxi (hki ▸ hk)
    · exact h k (by simpa using hki) (openCell_subset_closedCell n k hk)
  rw [hcompl]
  exact ((isClosed_skeletonLT_union_iUnion_closedCell n _).preimage
    continuous_subtypeVal).isOpen_compl

/-- The points of an open set `W` which a continuous map `φ` of `W` into the `n`-skeleton sends into
an open `n`-cell form an open set. -/
lemma isOpen_inter_preimage_openCell {M : Type*} [TopologicalSpace M] {φ : M → X} {W : Set M}
    (hW : IsOpen W) (hφ : ContinuousOn φ W)
    (hφW : MapsTo φ W (skeletonLT C ((n + 1 : ℕ) : ℕ∞))) (i : cell C n) :
    IsOpen (W ∩ φ ⁻¹' openCell n i) := by
  obtain ⟨O, hO, hOi⟩ := isOpen_induced_iff.1 (isOpen_preimage_val_openCell n Subset.rfl i)
  convert hφ.isOpen_inter_preimage hW hO using 1
  ext y
  refine and_congr_right fun hy ↦ ?_
  exact (Set.ext_iff.1 hOi ⟨φ y, hφW hy⟩).symm

/-- The inverse of the characteristic map of an `n`-cell `i`, as a chart of the `n`-skeleton
`skeletonLT C (n + 1)` whose source is the open cell and whose target is the open unit ball.
Outside the closed unit ball the inverse chart is extended by the radial retraction. -/
noncomputable def openCellChart (i : cell C n) :
    OpenPartialHomeomorph (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) (Fin n → ℝ) where
  toFun x := (map n i).symm x
  invFun y := ⟨map n i (radialRetraction 1 y), map_mem_skeletonLT_succ i <| by
    rw [norm_radialRetraction zero_le_one]
    exact min_le_right _ _⟩
  source := Subtype.val ⁻¹' openCell n i
  target := ball 0 1
  map_source' x hx := map_symm_mem_ball n hx
  map_target' y hy := by
    rw [mem_preimage, Subtype.coe_mk, radialRetraction_of_norm_le (mem_ball_zero_iff.1 hy).le]
    exact ⟨y, hy, rfl⟩
  left_inv' x hx := Subtype.ext <| by
    rw [Subtype.coe_mk,
      radialRetraction_of_norm_le (mem_ball_zero_iff.1 (map_symm_mem_ball n hx)).le]
    exact map_map_symm n hx
  right_inv' y hy := by
    rw [Subtype.coe_mk, radialRetraction_of_norm_le (mem_ball_zero_iff.1 hy).le]
    exact (map n i).left_inv (by rwa [source_eq])
  open_source := isOpen_preimage_val_openCell n Subset.rfl i
  open_target := isOpen_ball
  continuousOn_toFun := (continuousOn_symm n i).comp continuous_subtypeVal.continuousOn
    fun x hx ↦ by rwa [target_map_eq_openCell]
  continuousOn_invFun := ((cellRetractMap n i).continuous.subtype_mk _).continuousOn

/-- The chart of an open cell is the inverse of its characteristic map. -/
@[simp]
lemma openCellChart_apply (i : cell C n) (x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) :
    openCellChart n i x = (map n i).symm x :=
  (rfl)

/-- The inverse of the chart of an open cell is the characteristic map, precomposed with the
radial retraction onto the closed unit ball. -/
@[simp]
lemma openCellChart_symm_apply_coe (i : cell C n) (y : Fin n → ℝ) :
    ((openCellChart n i).symm y : X) = map n i (radialRetraction 1 y) :=
  (rfl)

/-- On the closed unit ball, the inverse of the chart of an open cell is the characteristic
map. -/
lemma openCellChart_symm_apply_coe_of_norm_le (i : cell C n) {y : Fin n → ℝ} (hy : ‖y‖ ≤ 1) :
    ((openCellChart n i).symm y : X) = map n i y := by
  rw [openCellChart_symm_apply_coe, radialRetraction_of_norm_le hy]

/-- The source of the chart of an open cell is the open cell. -/
@[simp]
lemma openCellChart_source (i : cell C n) :
    (openCellChart n i).source =
      (Subtype.val ⁻¹' openCell n i : Set (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) :=
  (rfl)

/-- The target of the chart of an open cell is the open unit ball. -/
@[simp]
lemma openCellChart_target (i : cell C n) : (openCellChart n i).target = ball 0 1 :=
  (rfl)

/-- The image of the open unit ball under the inverse of the chart of an open cell is the open
cell. -/
lemma openCellChart_symm_image_ball (i : cell C n) :
    (openCellChart n i).symm '' ball 0 1 =
      (Subtype.val ⁻¹' openCell n i : Set (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) :=
  (openCellChart n i).symm_image_target_eq_source

/-- **The open `n`-cells form a topological disjoint union of open balls.**  This is a
homeomorphism from the disjoint union of one open unit ball for each `n`-cell onto the union of
the open `n`-cells, which by `TauCeti.skeletonLT_succ_diff_skeletonLT` is the difference of the
`n`-skeleton and the `(n-1)`-skeleton.  Its forward and inverse maps are described by
`TauCeti.iUnionOpenCellHomeomorph_apply` and `TauCeti.iUnionOpenCellHomeomorph_symm_apply`. -/
noncomputable def iUnionOpenCellHomeomorph :
    (Σ _ : cell C n, (ball (0 : Fin n → ℝ) 1)) ≃ₜ
      (⋃ k : cell C n, openCell (C := C) n k : Set X) :=
  -- The characteristic maps are jointly bijective: individual maps are injective on the open
  -- ball, distinct open cells are disjoint, and the open cells cover the target.
  (Equiv.ofBijective
    (fun p : Σ _ : cell C n, (ball (0 : Fin n → ℝ) 1) ↦
      (⟨map n p.1 p.2, mem_iUnion.2 ⟨p.1, p.2, p.2.property, rfl⟩⟩ :
        (⋃ k : cell C n, openCell (C := C) n k : Set X)))
    (by
      constructor
      · rintro ⟨i, y⟩ ⟨j, z⟩ h
        have h' : map n i (y : Fin n → ℝ) = map n j (z : Fin n → ℝ) := congrArg Subtype.val h
        obtain rfl : i = j := by
          by_contra hij
          have hmi : map n i (y : Fin n → ℝ) ∈ openCell (C := C) n i := ⟨y, y.property, rfl⟩
          have hmj : map n i (y : Fin n → ℝ) ∈ openCell (C := C) n j := ⟨z, z.property, h'.symm⟩
          exact (disjoint_openCell_of_ne fun hh ↦
            hij (eq_of_heq (Sigma.mk.inj_iff.1 hh).2)).notMem_of_mem_left hmi hmj
        exact congrArg (Sigma.mk i) (Subtype.ext
          ((map n i).injOn
              (by rw [source_eq]; exact y.property) (by rw [source_eq]; exact z.property) h'))
      · rintro ⟨x, hx⟩
        obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hx
        exact ⟨⟨i, ⟨y, hy⟩⟩, rfl⟩)).toHomeomorphOfContinuousOpen
    -- Continuity holds on each summand by continuity of its characteristic map.
    (continuous_sigma fun i ↦ Continuous.subtype_mk
      ((continuousOn n i).mono ball_subset_closedBall).domRestrict _)
    -- Each summand embeds onto an open cell, so the assembled map is open.
    (isOpenMap_sigma.2 fun i ↦ by
      -- On the summand `i` the map is `openCellHomeomorph n i` followed by the inclusion of the
      -- open cell `i`, whose range is open in the union.
      have hemb : IsEmbedding fun y : ball (0 : Fin n → ℝ) 1 ↦
          (⟨map n i y, mem_iUnion.2 ⟨i, y, y.property, rfl⟩⟩ :
            (⋃ k : cell C n, openCell (C := C) n k : Set X)) :=
        (IsEmbedding.inclusion (subset_iUnion (fun k ↦ openCell (C := C) n k) i)).comp
          (openCellHomeomorph n i).isEmbedding
      have hrange : (range fun y : ball (0 : Fin n → ℝ) 1 ↦
          (⟨map n i y, mem_iUnion.2 ⟨i, y, y.property, rfl⟩⟩ :
            (⋃ k : cell C n, openCell (C := C) n k : Set X))) =
          Subtype.val ⁻¹' openCell (C := C) n i := by
        ext x
        exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ ⟨y, y.property, rfl⟩, fun ⟨y, hy, hxy⟩ ↦ ⟨⟨y, hy⟩,
            Subtype.ext hxy⟩⟩
      exact (IsOpenEmbedding.mk hemb (hrange ▸ isOpen_preimage_val_openCell n
        (iUnion_subset fun k ↦ openCell_subset_skeletonLT n k) i)).isOpenMap)

/-- The homeomorphism onto the union of the open `n`-cells is the assembled characteristic map. -/
@[simp]
lemma iUnionOpenCellHomeomorph_apply (p : Σ _ : cell C n, (ball (0 : Fin n → ℝ) 1)) :
    (iUnionOpenCellHomeomorph n p : X) = map n p.1 p.2 := (rfl)

/-- **The inverse of the homeomorphism onto the union of the open `n`-cells.**  A point lying in
the open cell `i` comes from the summand indexed by `i`, with coordinate its image under the
inverse characteristic map of that cell.  This is not a `simp` lemma: the cell `i` is determined
by `x` only through the hypothesis, so `simp` could never instantiate it. -/
lemma iUnionOpenCellHomeomorph_symm_apply {i : cell C n}
    {x : (⋃ k : cell C n, openCell (C := C) n k : Set X)} (hx : (x : X) ∈ openCell (C := C) n i) :
    (iUnionOpenCellHomeomorph n).symm x = ⟨i, ⟨(map n i).symm x, map_symm_mem_ball n hx⟩⟩ := by
  rw [Homeomorph.symm_apply_eq]
  exact Subtype.ext (map_map_symm n hx).symm

end TauCeti
