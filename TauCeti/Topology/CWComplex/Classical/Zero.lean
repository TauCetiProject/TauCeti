/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
import TauCeti.Topology.CWComplex.Classical.PathComponent

/-!
# The zero-skeleton of a CW complex

The points of the zero-skeleton correspond to zero-cells (`TauCeti.zeroCellEquiv`), and its topology
is discrete (`TauCeti.zeroSkeletonDiscreteTopology`). A point of the
zero-skeleton is a subcomplex by itself (`TauCeti.singletonSubcomplex`), whose only cell is the
zero-cell at that point; this is how a CW complex based at a zero-cell is regarded as a CW complex
relative to its basepoint. A nonempty CW complex has a zero-cell (`TauCeti.nonempty_cell_zero`),
in any topological space: the boundary sphere of a cell of positive dimension is nonempty and lies
in cells of lower dimension.

For a CW complex relative to a base `D`, the zero-skeleton is `D` together with the points of the
zero-cells, which lie outside `D` (`TauCeti.coe_zeroCellCenter_notMem_base`). If all cells whose
open cell misses a point have positive dimension, then every zero-cell is at that point
(`TauCeti.map_zero_eq_of_forall_notMem_openCell`). The base and each of these points are open and
closed in the zero-skeleton, so a map from a preconnected space into the zero-skeleton stays
in `D` or is constant at the point of a single zero-cell
(`TauCeti.forall_mem_base_or_exists_forall_eq_zeroCellCenter`); for an absolute CW complex, whose
base is empty, such a map from a nonempty space is constant.
-/

public section

noncomputable section

open Topology Topology.RelCWComplex

universe w

namespace TauCeti

section Relative

variable {X : Type w} [TopologicalSpace X] [T2Space X] (C : Set X) {D : Set X} [RelCWComplex C D]

/-- The centre of a zero-cell, the image of the unique point of `Fin 0 → ℝ`. -/
theorem coe_zeroCellCenter_eq_map_vecEmpty (i : cell C 0) :
    (zeroCellCenter C i : X) = map 0 i ![] := by
  rw [coe_zeroCellCenter, Subsingleton.elim (0 : Fin 0 → ℝ) ![]]

variable {C} in
omit [T2Space X] in
/-- If every cell whose open cell misses a point `x` has positive dimension, then `x` is the image
of every zero-cell. -/
theorem map_zero_eq_of_forall_notMem_openCell {x : X}
    (h : ∀ n (e : cell C n), x ∉ openCell n e → 0 < n) (e : cell C 0) : map 0 e 0 = x := by
  have he : x ∈ openCell 0 e := by_contra fun hx ↦ (h 0 e hx).false
  simpa [openCell_zero_eq_singleton, Matrix.empty_eq, eq_comm] using he

/-- Distinct zero-cells have distinct centres. -/
theorem zeroCellCenter_injective : Function.Injective (zeroCellCenter C) := fun _ _ h ↦
  injective_map_zero C <| by
    simpa only [coe_zeroCellCenter_eq_map_vecEmpty] using congrArg Subtype.val h

/-- The centre of a zero-cell of a relative CW complex is not in the base. -/
theorem coe_zeroCellCenter_notMem_base (i : cell C 0) : (zeroCellCenter C i : X) ∉ D := by
  simpa [skeletonLT_zero_eq_base] using map_zero_notMem_skeletonLT i

variable {C} in
/-- The zero-skeleton of a relative CW complex consists of the points of the base and the images of
the zero-cells. -/
lemma _root_.Topology.RelCWComplex.mem_skeletonLT_one_iff {x : X} :
    x ∈ skeletonLT C 1 ↔ x ∈ D ∨ ∃ i : cell C 0, map 0 i 0 = x := by
  simp [mem_skeletonLT_iff, openCell_zero_eq_singleton, Matrix.empty_eq, eq_comm]

variable {C} in
/-- **A map from a preconnected space into the zero-skeleton of a relative CW complex** stays in
the base, or is constant at the centre of a single zero-cell: the zero-skeleton is the base together
with the centres of the zero-cells, and the base and each of these points are open and closed in
it. -/
theorem forall_mem_base_or_exists_forall_eq_zeroCellCenter {Z : Type*} [TopologicalSpace Z]
    [PreconnectedSpace Z] (g : C(Z, X)) (hg : ∀ z, g z ∈ skeletonLT C ((1 : ℕ) : ℕ∞)) :
    (∀ z, g z ∈ D) ∨ ∃ i : cell C 0, ∀ z, g z = zeroCellCenter C i := by
  rcases isEmpty_or_nonempty Z with hZ | ⟨⟨z₀⟩⟩
  · exact .inl fun z ↦ isEmptyElim z
  by_cases hz₀ : g z₀ ∈ D
  · exact .inl (forall_mem_of_subset_skeletonLT_one (skeletonLT C 1).base_subset
      (by rw [Set.inter_self]; exact isClosedBase C) (by simp) g (by exact_mod_cast hg) hz₀)
  -- Otherwise `g z₀` is the centre of a zero-cell.
  obtain ⟨i, hi⟩ := (mem_skeletonLT_one_iff.1 (by exact_mod_cast hg z₀)).resolve_left hz₀
  replace hi := hi.symm.trans (coe_zeroCellCenter i).symm
  have hiD := coe_zeroCellCenter_notMem_base C i
  -- The complement of this point in the zero-skeleton meets the base in the whole base.
  have hc : ((skeletonLT C 1 : Set X) \ {(zeroCellCenter C i : X)}) ∩ D = D :=
    Set.inter_eq_right.2 fun x hx ↦ ⟨(skeletonLT C 1).base_subset hx, fun h ↦ hiD (h ▸ hx)⟩
  exact .inr ⟨i, fun z ↦ forall_mem_of_subset_skeletonLT_one
    (Set.singleton_subset_iff.2 (zeroCellCenter C i).property)
    (by rw [Set.singleton_inter_eq_empty.2 hiD]; exact isClosed_empty)
    (by rw [hc]; exact isClosedBase C) g (by exact_mod_cast hg) hi z⟩

end Relative

/-- **A nonempty CW complex has a `0`-cell.** No separation axiom is needed: every point is joined
to the point of a `0`-cell. -/
theorem nonempty_cell_zero {Y : Type*} [TopologicalSpace Y] {K : Set Y}
    [CWComplex K] (hK : K.Nonempty) : Nonempty (cell K 0) := by
  obtain ⟨x, hx⟩ := hK
  exact (exists_joinedIn_map_zero hx).nonempty

variable {X : Type w} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]

variable {C} in
/-- The points of the zero-skeleton of a CW complex are the images of the zero-cells. -/
lemma _root_.Topology.CWComplex.mem_skeletonLT_one_iff {x : X} :
    x ∈ skeletonLT C 1 ↔ ∃ i : cell C 0, map 0 i 0 = x := by
  simp [RelCWComplex.mem_skeletonLT_one_iff]

variable {C} in
/-- The zero-skeleton of a CW complex with a single zero-cell is a point: the case of an empty
base of `TauCeti.skeletonLT_one_eq_insert`, stated for a given zero-cell `i`. -/
theorem skeletonLT_one_eq_singleton [Subsingleton (cell C 0)] (i : cell C 0) :
    (skeletonLT C 1 : Set X) = {map 0 i 0} := by
  let := uniqueOfSubsingleton i
  rw [skeletonLT_one_eq_insert, insert_empty_eq, Subsingleton.elim default i]

/-- The zero-cells are in bijection with the points of the zero-skeleton. -/
def zeroCellEquiv : cell C 0 ≃ ↑(skeletonLT C ((1 : ℕ) : ℕ∞)) :=
  Equiv.ofBijective (zeroCellCenter C) ⟨zeroCellCenter_injective C,
    fun ⟨x, hx⟩ ↦ by
      obtain ⟨i, hi⟩ := CWComplex.mem_skeletonLT_one_iff.1 (by exact_mod_cast hx)
      exact ⟨i, Subtype.ext ((coe_zeroCellCenter i).trans hi)⟩⟩

@[simp]
lemma zeroCellEquiv_apply (i : cell C 0) :
    zeroCellEquiv C i = zeroCellCenter C i := (rfl)

/-- The zero-skeleton has the discrete topology: each of its cells consists of one point. -/
instance zeroSkeletonDiscreteTopology :
    DiscreteTopology (↑(skeletonLT C ((1 : ℕ) : ℕ∞))) := by
  let E : CWComplex.Subcomplex C := skeletonLT C ((1 : ℕ) : ℕ∞)
  refine discreteTopology_iff_forall_isClosed.mpr fun A ↦ ?_
  -- Every subset of `E` is closed, since `E` only has zero-cells, which are points.
  have hc : IsClosed (Subtype.val '' A) :=
    (CWComplex.closed E (Subtype.val '' A) (Subtype.coe_image_subset _ A)).2 fun n j ↦ by
      obtain rfl : n = 0 := by
        rw [CWComplex.Subcomplex.cell_def] at j
        simpa [E, skeletonLT_I] using j.property
      rw [closedCell_zero_eq_singleton]
      exact ((Set.finite_singleton _).subset Set.inter_subset_right).isClosed
  exact Subtype.val_injective.preimage_image A ▸ hc.preimage continuous_subtypeVal

variable {C} in
/-- An open cell containing a point of the zero-skeleton is a zero-cell. -/
lemma eq_zero_of_mem_skeletonLT_one_of_mem_openCell {y : X} (hy : y ∈ skeletonLT C 1) {n : ℕ}
    {j : cell C n} (h : y ∈ openCell n j) : n = 0 := by
  by_contra hn
  exact Set.disjoint_left.1 (CWComplex.disjoint_skeletonLT_openCell
    (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)) hy h

variable {C} in
/-- The closed cell whose open cell contains a point `x` of the zero-skeleton is `{x}`. -/
lemma closedCell_eq_singleton_of_mem_openCell {x : X} (hx : x ∈ skeletonLT C 1) {n : ℕ}
    {j : cell C n} (hj : x ∈ openCell n j) : closedCell n j = {x} := by
  obtain rfl := eq_zero_of_mem_skeletonLT_one_of_mem_openCell hx hj
  rw [openCell_zero_eq_singleton, Set.mem_singleton_iff] at hj
  rw [closedCell_zero_eq_singleton, hj]

variable {C} in
/-- **A zero-cell is a subcomplex.** A point `x` of the zero-skeleton of `C` forms a subcomplex of
`C`, whose cells are the cells whose open cell contains `x`: the zero-cell at `x`, and no others. -/
def singletonSubcomplex {x : X} (hx : x ∈ skeletonLT C 1) : CWComplex.Subcomplex C :=
  CWComplex.Subcomplex.mk' C {x} (fun n ↦ {j | x ∈ openCell n j})
    (fun _ j ↦ (closedCell_eq_singleton_of_mem_openCell hx j.property).subset)
    (by
      refine Set.Subset.antisymm (Set.iUnion₂_subset fun _ j ↦ ?_) (Set.singleton_subset_iff.2 ?_)
      · exact (openCell_subset_closedCell _ _).trans
          (closedCell_eq_singleton_of_mem_openCell hx j.property).subset
      · obtain ⟨n, -, j, hj⟩ := CWComplex.mem_skeletonLT_iff.1 hx
        exact Set.mem_iUnion₂.2 ⟨n, ⟨j, hj⟩, hj⟩)

variable {C} in
/-- The subcomplex of a zero-cell `x` is the singleton `{x}`. -/
@[simp]
theorem coe_singletonSubcomplex {x : X} (hx : x ∈ skeletonLT C 1) :
    (singletonSubcomplex hx : Set X) = {x} :=
  (rfl)

variable {C} in
/-- The cells of the subcomplex of a zero-cell `x` are the cells whose open cell contains `x`. -/
@[simp]
theorem mem_singletonSubcomplex_I {x : X} (hx : x ∈ skeletonLT C 1) {n : ℕ} (j : cell C n) :
    j ∈ (singletonSubcomplex hx).I n ↔ x ∈ openCell n j :=
  Iff.rfl

/-- The stage before the zero-skeleton is empty for an absolute CW complex. -/
instance zeroSkeletonPreviousIsEmpty : IsEmpty (↑(skeletonLT C ((0 : ℕ) : ℕ∞))) :=
  ⟨fun x ↦ by simpa [← SetLike.mem_coe, CWComplex.skeletonLT_zero_eq_empty] using x.property⟩

end TauCeti
