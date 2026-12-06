/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic

/-!
# The zero-skeleton of a CW complex

The points of the zero-skeleton correspond to zero-cells. Its topology is discrete, while the
preceding skeleton is empty, so a map from a connected space into the zero-skeleton is constant
at the point of a single zero-cell (`TauCeti.exists_forall_eq_zeroCellPoint`). A point of the
zero-skeleton is a subcomplex by itself (`TauCeti.singletonSubcomplex`), whose only cell is the
zero-cell at that point; this is how a CW complex based at a zero-cell is regarded as a CW complex
relative to its basepoint.

For a CW complex relative to a base `D`, the zero-skeleton is `D` together with the points of the
zero-cells, which lie outside `D` (`TauCeti.coe_zeroCellPoint_notMem_base`). The base and each of
these points are open and closed in the zero-skeleton, so a map from a preconnected space into the
zero-skeleton stays in `D` or is constant at the point of a single zero-cell
(`TauCeti.forall_mem_base_or_exists_forall_eq_zeroCellPoint`).
-/

public section

noncomputable section

open Topology Topology.RelCWComplex

universe w

namespace TauCeti

section Relative

variable {X : Type w} [TopologicalSpace X] [T2Space X] (C : Set X) {D : Set X} [RelCWComplex C D]

/-- The characteristic point of a zero-cell, regarded as a point of the zero-skeleton. -/
def zeroCellPoint (i : cell C 0) : ↑(skeletonLT C ((1 : ℕ) : ℕ∞)) :=
  ⟨map 0 i ![], closedCell_subset_skeletonLT 0 i (by simp [closedCell_zero_eq_singleton])⟩

/-- The point of a zero-cell is the image of the unique point of `Fin 0 → ℝ` under its
characteristic map. -/
@[simp]
theorem coe_zeroCellPoint (i : cell C 0) : (zeroCellPoint C i : X) = map 0 i ![] := (rfl)

/-- Distinct zero-cells have distinct points. -/
theorem zeroCellPoint_injective : Function.Injective (zeroCellPoint C) :=
  fun _ _ h ↦ injective_map_zero C (congrArg Subtype.val h)

/-- The point of a zero-cell of a relative CW complex is not in the base. -/
theorem coe_zeroCellPoint_notMem_base (i : cell C 0) : (zeroCellPoint C i : X) ∉ D :=
  Set.disjoint_left.1 (disjointBase 0 i) (by simp [openCell_zero_eq_singleton])

variable {C} in
/-- **A map from a preconnected space into the zero-skeleton of a relative CW complex** stays in
the base, or is constant at the point of a single zero-cell: the zero-skeleton is the base together
with the points of the zero-cells, and the base and each of these points are open and closed in
it. -/
theorem forall_mem_base_or_exists_forall_eq_zeroCellPoint {Z : Type*} [TopologicalSpace Z]
    [PreconnectedSpace Z] [Nonempty Z] (g : C(Z, X))
    (hg : ∀ z, g z ∈ skeletonLT C ((1 : ℕ) : ℕ∞)) :
    (∀ z, g z ∈ D) ∨ ∃ i : cell C 0, ∀ z, g z = zeroCellPoint C i := by
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  have hDs : D ⊆ skeletonLT C 1 := fun x hx ↦
    skeletonLT_monotone (C := C) zero_le_one
      (by rw [← SetLike.mem_coe, skeletonLT_zero_eq_base]; exact hx)
  by_cases hz₀ : g z₀ ∈ D
  · refine .inl (forall_mem_of_subset_skeletonLT_one hDs
      (by rw [Set.inter_self]; exact isClosedBase C) (by simp) g (by exact_mod_cast hg) hz₀)
  · -- Otherwise `g z₀` is the point of a zero-cell.
    obtain ⟨m, hm, i, hi⟩ := (mem_skeletonLT_iff.1 (by exact_mod_cast hg z₀)).resolve_left hz₀
    obtain rfl : m = 0 := by simpa using hm
    rw [openCell_zero_eq_singleton, Set.mem_singleton_iff] at hi
    have hiD : map 0 i ![] ∉ D := coe_zeroCellPoint_notMem_base C i
    -- The complement of this point in the zero-skeleton meets the base in the whole base.
    have hc : ((skeletonLT C 1 : Set X) \ {map 0 i ![]}) ∩ D = D := by
      refine Set.inter_eq_right.2 fun x hx ↦ ⟨hDs hx, ?_⟩
      rintro rfl
      exact hiD hx
    refine .inr ⟨i, fun z ↦ forall_mem_of_subset_skeletonLT_one (B := {map 0 i ![]})
      (Set.singleton_subset_iff.2 (zeroCellPoint C i).property)
      (by rw [Set.singleton_inter_eq_empty.2 hiD]; exact isClosed_empty)
      (by rw [hc]; exact isClosedBase C) g (by exact_mod_cast hg) hi z⟩

end Relative

variable {X : Type w} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]

/-- The zero-cells are in bijection with the points of the zero-skeleton. -/
def zeroCellEquiv : cell C 0 ≃ ↑(skeletonLT C ((1 : ℕ) : ℕ∞)) :=
  Equiv.ofBijective (zeroCellPoint C) ⟨zeroCellPoint_injective C,
    fun ⟨x, hx⟩ ↦ by
      obtain ⟨m, hm, i, hi⟩ := CWComplex.mem_skeletonLT_iff.mp hx
      obtain rfl : m = 0 := by simpa using hm
      rw [openCell_zero_eq_singleton] at hi
      exact ⟨i, Subtype.ext hi.symm⟩⟩

@[simp]
lemma zeroCellEquiv_apply (i : cell C 0) :
    zeroCellEquiv C i = zeroCellPoint C i := (rfl)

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
/-- **A map from a preconnected space into the zero-skeleton is constant**, at the point of a
single zero-cell, since the zero-skeleton is discrete. -/
theorem exists_forall_eq_zeroCellPoint {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    [Nonempty Z] {g : Z → X} (hg : Continuous g)
    (hgC : ∀ z, g z ∈ skeletonLT C ((1 : ℕ) : ℕ∞)) :
    ∃ i : cell C 0, ∀ z, g z = zeroCellPoint C i := by
  let e : Z → skeletonLT C ((1 : ℕ) : ℕ∞) := fun z ↦ ⟨g z, hgC z⟩
  have he : Continuous e := hg.subtype_mk _
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  refine ⟨(zeroCellEquiv C).symm (e z₀), fun z ↦ ?_⟩
  rw [← zeroCellEquiv_apply, Equiv.apply_symm_apply, ← he.isConst_of_preconnectedSpace z z₀]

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
