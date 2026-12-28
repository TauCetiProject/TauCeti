/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Finite
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Order.AtTopBotIxx
import TauCeti.Topology.MetricSpace.Pseudo.Pi

/-!
# The CW structure on the real line

The real line is a one-dimensional CW complex whose vertices are the integers and whose edges are
the intervals between consecutive integers (`TauCeti.realCWComplex`). The `0`-cells and the
`1`-cells are both indexed by `ℤ`, through `TauCeti.realCellZeroEquiv` and
`TauCeti.realCellOneEquiv`: the `0`-cell of `k` is the point `k`, and the `1`-cell of `k` is the
interval from `k` to `k + 1`, whose characteristic map is affine and increasing.

The structure is a definition and not a global instance, since `ℝ` carries many CW structures.

## Main definitions

* `TauCeti.realCWComplex`: the CW structure on `ℝ` with vertices the integers.
* `TauCeti.realCellZeroEquiv`, `TauCeti.realCellOneEquiv`: the indexing of its cells by `ℤ`.

## Main results

* `TauCeti.openCell_zero_realCWComplex`, `TauCeti.openCell_one_realCWComplex`,
  `TauCeti.closedCell_one_realCWComplex`, `TauCeti.cellFrontier_one_realCWComplex`: the cells as
  subsets of `ℝ`.
* `TauCeti.isEmpty_cell_realCWComplex`: there are no cells of dimension at least `2`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Chapter 0.
-/

public section

open Filter Metric Set Topology Topology.RelCWComplex

namespace TauCeti

noncomputable section

/-- The affine homeomorphism carrying the closed unit ball of `Fin 1 → ℝ` to `[k, k + 1]`. -/
private def realEdgeHomeomorph (k : ℤ) : (Fin 1 → ℝ) ≃ₜ ℝ :=
  (Homeomorph.funUnique (Fin 1) ℝ).trans (affineHomeomorph (1 / 2) (k + 1 / 2) (by norm_num))

private lemma realEdgeHomeomorph_apply (k : ℤ) (x : Fin 1 → ℝ) :
    realEdgeHomeomorph k x = 1 / 2 * x 0 + (k + 1 / 2) :=
  rfl

private lemma image_realEdgeHomeomorph_preimage_eval (k : ℤ) (s : Set ℝ) :
    realEdgeHomeomorph k '' (Function.eval default ⁻¹' s) =
      affineHomeomorph (1 / 2 : ℝ) (k + 1 / 2) (by norm_num) '' s := by
  conv_rhs => rw [← image_preimage_eq s (Homeomorph.funUnique (Fin 1) ℝ).surjective, image_image]
  -- `Homeomorph.funUnique` is evaluation at `default` by definition.
  rfl

private lemma image_realEdgeHomeomorph_ball (k : ℤ) :
    realEdgeHomeomorph k '' ball 0 1 = Ioo (k : ℝ) (k + 1) := by
  rw [Pi.ball_unique, image_realEdgeHomeomorph_preimage_eval, Pi.zero_apply, Real.ball_eq_Ioo,
    affineHomeomorph_image_Ioo _ _ _ _ (by norm_num)]
  congr 1 <;> ring

private lemma image_realEdgeHomeomorph_closedBall (k : ℤ) :
    realEdgeHomeomorph k '' closedBall 0 1 = Icc (k : ℝ) (k + 1) := by
  rw [Pi.closedBall_unique, image_realEdgeHomeomorph_preimage_eval, Pi.zero_apply,
    Real.closedBall_eq_Icc, affineHomeomorph_image_Icc _ _ _ _ (by norm_num)]
  congr 1 <;> ring

private lemma image_realEdgeHomeomorph_sphere (k : ℤ) :
    realEdgeHomeomorph k '' sphere 0 1 = {(k : ℝ), (k : ℝ) + 1} := by
  rw [← closedBall_sdiff_ball, image_sdiff (realEdgeHomeomorph k).injective,
    image_realEdgeHomeomorph_closedBall, image_realEdgeHomeomorph_ball,
    Icc_sdiff_Ioo_same (by linarith)]

/-- The characteristic map of the edge from `k` to `k + 1`. -/
private def realEdgeMap (k : ℤ) : PartialEquiv (Fin 1 → ℝ) ℝ :=
  (realEdgeHomeomorph k).toEquiv.toPartialEquivOfImageEq (ball 0 1) (Ioo (k : ℝ) (k + 1))
    (image_realEdgeHomeomorph_ball k)

/-- The cells of the real line: a vertex and an edge for every integer. -/
private def RealCell : ℕ → Type
  | 0 => ℤ
  | 1 => ℤ
  | _ + 2 => Empty

/-- The characteristic maps of the real line. -/
private def realCellMap : (n : ℕ) → RealCell n → PartialEquiv (Fin n → ℝ) ℝ
  | 0, k => .single 0 (Int.cast (R := ℝ) k)
  | 1, k => realEdgeMap k
  | _ + 2, i => Empty.elim i

private lemma pairwiseDisjoint_realCellMap :
    (univ : Set (Σ n, RealCell n)).PairwiseDisjoint fun i ↦ realCellMap i.1 i.2 '' ball 0 1 := by
  have h01 (k l : ℤ) : Disjoint (realCellMap 0 k '' ball 0 1) (realCellMap 1 l '' ball 0 1) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, -, rfl⟩ hx
    obtain ⟨h₁, h₂⟩ : (k : ℝ) ∈ Ioo (l : ℝ) (l + 1) := image_realEdgeHomeomorph_ball l ▸ hx
    norm_cast at h₁ h₂
    omega
  rintro ⟨m, i⟩ - ⟨n, j⟩ - hne
  match m, i, n, j with
  | 0, k, 0, l =>
    refine disjoint_left.2 ?_
    rintro _ ⟨x, -, rfl⟩ ⟨y, -, hy⟩
    exact hne (Sigma.ext rfl (heq_of_eq (Int.cast_injective (α := ℝ) hy.symm)))
  | 0, k, 1, l => exact h01 k l
  | 1, k, 0, l => exact (h01 l k).symm
  | 1, k, 1, l =>
    have hkl : k ≠ l := fun h ↦ hne (Sigma.ext rfl (heq_of_eq h))
    exact (Set.pairwise_disjoint_Ioo_intCast ℝ hkl).mono (image_realEdgeHomeomorph_ball k).subset
      (image_realEdgeHomeomorph_ball l).subset
  | _ + 2, i, _, _ | _, _, _ + 2, i => exact Empty.elim i

private lemma mapsTo_realCellMap (n : ℕ) (i : RealCell n) :
    ∃ I : Π m, Finset (RealCell m), MapsTo (realCellMap n i) (sphere 0 1)
      (⋃ (m < n) (j ∈ I m), realCellMap m j '' closedBall 0 1) := by
  match n, i with
  | 0, _ =>
    exact ⟨fun _ ↦ ∅, fun x hx ↦ ((sphere_eq_empty_of_subsingleton one_ne_zero).subset hx).elim⟩
  | 1, (k : ℤ) =>
    let I : Π m, Finset (RealCell m)
      | 0 => ({k, k + 1} : Finset ℤ)
      | _ + 1 => ∅
    refine ⟨I, fun x hx ↦ ?_⟩
    -- Both end points are among the vertices `k` and `k + 1`.
    have hvertex (l : ℤ) (hl : l ∈ ({k, k + 1} : Finset ℤ)) :
        (l : ℝ) ∈ ⋃ (m < 1) (j ∈ I m), realCellMap m j '' closedBall 0 1 :=
      mem_iUnion₂.2 ⟨0, zero_lt_one, mem_iUnion₂.2 ⟨l, hl, 0, by simp, rfl⟩⟩
    obtain h | h := (image_realEdgeHomeomorph_sphere k).subset (mem_image_of_mem _ hx)
    · have h' : realCellMap 1 k x = (k : ℝ) := h
      exact h' ▸ hvertex k (by simp)
    · have h' : realCellMap 1 k x = ((k + 1 : ℤ) : ℝ) := h.trans (by simp)
      exact h' ▸ hvertex (k + 1) (by simp)
  | _ + 2, i => exact Empty.elim i

/-- **The CW structure on the real line** with a vertex at every integer and an edge between any
two consecutive integers. -/
@[instance_reducible]
def realCWComplex : CWComplex (univ : Set ℝ) where
  cell := RealCell
  map := realCellMap
  source_eq
    | 0, _ => by ext x; simp [realCellMap, Subsingleton.elim x 0]
    | 1, _ => rfl
    | _ + 2, i => Empty.elim i
  continuousOn
    | 0, _ => continuousOn_const
    | 1, k => (realEdgeHomeomorph k).continuous.continuousOn
    | _ + 2, i => Empty.elim i
  continuousOn_symm
    | 0, _ => continuousOn_const
    | 1, k => (realEdgeHomeomorph k).symm.continuous.continuousOn
    | _ + 2, i => Empty.elim i
  pairwiseDisjoint' := pairwiseDisjoint_realCellMap
  mapsTo' := mapsTo_realCellMap
  closed' A _ hA := by
    -- The edges form a locally finite closed cover of the line.
    have hlf : LocallyFinite fun k : ℤ ↦ A ∩ Icc (k : ℝ) (k + 1) :=
      (locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop
        (tendsto_atBot_add_const_right _ _ (tendsto_intCast_atBot_iff.2 tendsto_id))).subset
        fun _ ↦ inter_subset_right
    have hclosed := hlf.isClosed_iUnion fun k ↦ image_realEdgeHomeomorph_closedBall k ▸ hA 1 k
    rwa [← inter_iUnion, iUnion_Icc_intCast, inter_univ] at hclosed
  union' := by
    refine eq_univ_of_univ_subset ?_
    rw [← iUnion_Icc_intCast (α := ℝ)]
    exact iUnion_subset fun k ↦ (image_realEdgeHomeomorph_closedBall k).superset.trans
      (subset_iUnion₂_of_subset 1 k subset_rfl)

attribute [local instance] realCWComplex

/-- The `0`-cells of the real line are indexed by the integers. -/
def realCellZeroEquiv : cell (univ : Set ℝ) 0 ≃ ℤ :=
  Equiv.refl ℤ

/-- The `1`-cells of the real line are indexed by the integers. -/
def realCellOneEquiv : cell (univ : Set ℝ) 1 ≃ ℤ :=
  Equiv.refl ℤ

/-- The `0`-cell of the real line indexed by `k` is the point `k`. -/
@[simp]
theorem map_zero_realCWComplex (i : cell (univ : Set ℝ) 0) (x : Fin 0 → ℝ) :
    map (C := (univ : Set ℝ)) 0 i x = realCellZeroEquiv i :=
  (rfl)

/-- The characteristic map of the `1`-cell of the real line indexed by `k` is the increasing affine
map from `[-1, 1]` onto `[k, k + 1]`. -/
@[simp]
theorem map_one_realCWComplex (i : cell (univ : Set ℝ) 1) (x : Fin 1 → ℝ) :
    map (C := (univ : Set ℝ)) 1 i x = realCellOneEquiv i + (x 0 + 1) / 2 :=
  (realEdgeHomeomorph_apply (realCellOneEquiv i) x).trans (by ring)

/-- The open `0`-cell of the real line indexed by `k` is the point `k`. -/
theorem openCell_zero_realCWComplex (i : cell (univ : Set ℝ) 0) :
    openCell (C := (univ : Set ℝ)) 0 i = {(realCellZeroEquiv i : ℝ)} := by
  rw [openCell_zero_eq_singleton, map_zero_realCWComplex]

/-- The open `1`-cell of the real line indexed by `k` is the open interval from `k` to `k + 1`. -/
@[simp]
theorem openCell_one_realCWComplex (i : cell (univ : Set ℝ) 1) :
    openCell (C := (univ : Set ℝ)) 1 i =
      Ioo (realCellOneEquiv i : ℝ) (realCellOneEquiv i + 1) :=
  image_realEdgeHomeomorph_ball (realCellOneEquiv i)

/-- The closed `1`-cell of the real line indexed by `k` is the closed interval from `k` to
`k + 1`. -/
@[simp]
theorem closedCell_one_realCWComplex (i : cell (univ : Set ℝ) 1) :
    closedCell (C := (univ : Set ℝ)) 1 i =
      Icc (realCellOneEquiv i : ℝ) (realCellOneEquiv i + 1) :=
  image_realEdgeHomeomorph_closedBall (realCellOneEquiv i)

/-- The frontier of the `1`-cell of the real line indexed by `k` consists of `k` and `k + 1`. -/
@[simp]
theorem cellFrontier_one_realCWComplex (i : cell (univ : Set ℝ) 1) :
    cellFrontier (C := (univ : Set ℝ)) 1 i =
      {(realCellOneEquiv i : ℝ), (realCellOneEquiv i : ℝ) + 1} :=
  image_realEdgeHomeomorph_sphere (realCellOneEquiv i)

/-- The real line has no cells of dimension at least `2`. -/
theorem isEmpty_cell_realCWComplex {n : ℕ} (hn : 2 ≤ n) : IsEmpty (cell (univ : Set ℝ) n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact inferInstanceAs (IsEmpty Empty)

/-- The CW structure on the real line is finite-dimensional. -/
theorem finiteDimensional_realCWComplex : RelCWComplex.FiniteDimensional (univ : Set ℝ) where
  eventually_isEmpty_cell := eventually_atTop.2 ⟨2, fun _ ↦ isEmpty_cell_realCWComplex⟩

end

end TauCeti
