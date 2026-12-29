/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Regular cell decompositions

A *regular cell decomposition* of a space `X` cuts `X` into closed cells, each the image of the
closed unit ball of a normed space under a continuous injective map (an embedding when the normed
space is proper and `X` is Hausdorff), whose open cells are disjoint and such that the boundary
sphere of every cell is a union of smaller cells. The cells are indexed by a partial order `P`. For
well-founded `P`, in particular for finitely many cells, the order is inclusion of closed cells
(`TauCeti.RegularCellDecomposition.closedCell_subset_closedCell_iff`). For instance, a finite graph
without loops on a closed surface, whose edges are embedded arcs with two distinct endpoints and
whose complementary regions are the interiors of embedded closed discs bounded by circles of the
graph, gives such a decomposition into points, arcs and discs.

In comparison with Mathlib's `Topology.CWComplex`, a cell is the unit ball of an arbitrary normed
space, its characteristic map is injective on the closed ball, and its boundary is a union of closed
cells. The weak topology is not assumed.

A finite regular cell decomposition of a Hausdorff space into unit balls of proper normed spaces is
triangulated by the order complex of `P`
(`TauCeti.RegularCellDecomposition.realizationHomeomorph`).

## Main definitions

* `TauCeti.RegularCellDecomposition`: a regular cell decomposition indexed by a partial order.
* `TauCeti.RegularCellDecomposition.closedCell`, `TauCeti.RegularCellDecomposition.openCell`: its
  closed and open cells.
* `TauCeti.RegularCellDecomposition.center`, `TauCeti.RegularCellDecomposition.coord`: the centre of
  a cell, and the coordinates on a closed cell.

## Main results

* `TauCeti.RegularCellDecomposition.closedCell_subset_closedCell_iff`: for well-founded `P`, `p ≤ q`
  if and only if the closed cell `p` lies in the closed cell `q`.
* `TauCeti.RegularCellDecomposition.exists_mem_openCell`: for well-founded `P`, every point of a
  closed cell lies in an open cell below it.
* `TauCeti.RegularCellDecomposition.compactSpace`: a space with a finite regular cell decomposition
  into unit balls of proper normed spaces is compact.

## References

* A. T. Lundell, S. Weingram, *The Topology of CW Complexes*, Van Nostrand Reinhold (1969)
  (regular CW complexes).
-/

public section

noncomputable section

open Metric Set

universe u v w

namespace TauCeti

/-- A **regular cell decomposition** of a space `X`, with cells indexed by a partial order `P`. The
closed cell `p` is the image of the closed unit ball of the real normed space `E p` under a
continuous injective map; the open cells are disjoint, the boundary sphere of the cell `p` is
carried onto the union of the closed cells `q < p`, and the closed cells cover `X`. -/
@[ext]
structure RegularCellDecomposition (P : Type*) [PartialOrder P] (E : P → Type*)
    [∀ p, NormedAddCommGroup (E p)] [∀ p, NormedSpace ℝ (E p)]
    (X : Type*) [TopologicalSpace X] where
  /-- The characteristic map of a cell, from the closed unit ball. -/
  map (p : P) : closedBall (0 : E p) 1 → X
  /-- The characteristic maps are continuous. -/
  continuous_map (p : P) : Continuous (map p)
  /-- The characteristic maps are injective. -/
  injective_map (p : P) : Function.Injective (map p)
  /-- Distinct open cells are disjoint. -/
  pairwise_disjoint_image_ball :
    Pairwise fun p q ↦ Disjoint (map p '' {v | ‖v.val‖ < 1}) (map q '' {v | ‖v.val‖ < 1})
  /-- The boundary of a cell is the union of the smaller cells. -/
  image_sphere (p : P) : map p '' {v | ‖v.val‖ = 1} = ⋃ q < p, range (map q)
  /-- The closed cells cover the space. -/
  iUnion_range : ⋃ p, range (map p) = univ

namespace RegularCellDecomposition

variable {P : Type v} [PartialOrder P] {E : P → Type w} [∀ p, NormedAddCommGroup (E p)]
  [∀ p, NormedSpace ℝ (E p)] {X : Type u} [TopologicalSpace X] (D : RegularCellDecomposition P E X)

/-- The closed cell `p`. -/
def closedCell (p : P) : Set X := range (D.map p)

/-- The open cell `p`. -/
def openCell (p : P) : Set X := D.map p '' {v | ‖v.val‖ < 1}

/-- The centre of the cell `p`, the image of `0` under the characteristic map. -/
def center (p : P) : X := D.map p ⟨0, mem_closedBall_self zero_le_one⟩

/-- The closed cell `p` consists of the values of the characteristic map of `p`. -/
theorem mem_closedCell_iff {p : P} {x : X} : x ∈ D.closedCell p ↔ ∃ v, D.map p v = x :=
  Iff.rfl

/-- The open cell `p` consists of the values of the characteristic map of `p` at the vectors of norm
less than `1`. -/
theorem mem_openCell_iff {p : P} {x : X} :
    x ∈ D.openCell p ↔ ∃ v : closedBall (0 : E p) 1, ‖v.val‖ < 1 ∧ D.map p v = x :=
  Iff.rfl

/-- The centre of the cell `p` is the value of its characteristic map at `0`. -/
theorem center_def (p : P) : D.center p = D.map p ⟨0, mem_closedBall_self zero_le_one⟩ :=
  (rfl)

/-- The characteristic map of `p` takes values in the closed cell `p`. -/
@[simp]
theorem map_mem_closedCell {p : P} (v : closedBall (0 : E p) 1) : D.map p v ∈ D.closedCell p :=
  mem_range_self v

/-- A vector of the closed unit ball goes to the open cell exactly when its norm is less than
`1`. -/
@[simp]
theorem map_mem_openCell_iff {p : P} {v : closedBall (0 : E p) 1} :
    D.map p v ∈ D.openCell p ↔ ‖v.val‖ < 1 :=
  (D.injective_map p).mem_set_image

/-- The centre of a cell lies in its open cell. -/
@[simp]
theorem center_mem_openCell (p : P) : D.center p ∈ D.openCell p := by
  simp [center_def]

/-- An open cell lies in its closed cell. -/
theorem openCell_subset_closedCell (p : P) : D.openCell p ⊆ D.closedCell p :=
  image_subset_range _ _

/-- The closed cells cover the space. -/
theorem exists_mem_closedCell (x : X) : ∃ p, x ∈ D.closedCell p :=
  mem_iUnion.1 (D.iUnion_range.symm ▸ mem_univ x)

/-- The characteristic map of `p` sends unit vectors into smaller cells. -/
theorem exists_lt_map_mem_closedCell {p : P} {v : closedBall (0 : E p) 1} (hv : ‖v.val‖ = 1) :
    ∃ q < p, D.map p v ∈ D.closedCell q := by
  have h : D.map p v ∈ D.map p '' {v | ‖v.val‖ = 1} := mem_image_of_mem _ hv
  simpa [D.image_sphere, mem_closedCell_iff] using h

/-- The closed cell `p` lies in the closed cell `q` for `p ≤ q`. -/
theorem closedCell_mono {p q : P} (h : p ≤ q) : D.closedCell p ⊆ D.closedCell q := by
  obtain rfl | h := h.eq_or_lt
  · exact subset_rfl
  · calc
      D.closedCell p ⊆ ⋃ r < q, range (D.map r) :=
        subset_iUnion₂ (s := fun r (_ : r < q) ↦ range (D.map r)) p h
      _ ⊆ D.closedCell q := D.image_sphere q ▸ image_subset_range _ _

/-- A point lies in at most one open cell. -/
theorem eq_of_mem_openCell {p q : P} {x : X} (hp : x ∈ D.openCell p) (hq : x ∈ D.openCell q) :
    p = q :=
  by_contra fun h ↦ (D.pairwise_disjoint_image_ball h).le_bot ⟨hp, hq⟩

open Classical in
/-- The coordinate of a point of the closed cell `p`, a vector of norm at most `1`: the inverse of
the characteristic map, extended by `0` outside the cell. -/
def coord (p : P) (x : X) : E p :=
  if h : x ∈ D.closedCell p then h.choose else 0

/-- The coordinate of a point outside the closed cell is `0`. -/
@[simp]
theorem coord_of_notMem {p : P} {x : X} (h : x ∉ D.closedCell p) : D.coord p x = 0 := by
  rw [coord, dite_eq_right h]

/-- Cell coordinates have norm at most `1`. -/
theorem norm_coord_le (p : P) (x : X) : ‖D.coord p x‖ ≤ 1 := by
  rw [coord]
  split_ifs with h
  · exact mem_closedBall_zero_iff.1 h.choose.property
  · simp

/-- The characteristic map recovers a point of the closed cell from its coordinate. -/
@[simp]
theorem map_coord {p : P} {x : X} (h : x ∈ D.closedCell p) :
    D.map p ⟨D.coord p x, mem_closedBall_zero_iff.2 (D.norm_coord_le p x)⟩ = x := by
  simp only [coord, dite_eq_left h]
  exact h.choose_spec

/-- The coordinate of the image of a vector of the closed unit ball is that vector. -/
@[simp]
theorem coord_map {p : P} (v : closedBall (0 : E p) 1) : D.coord p (D.map p v) = v :=
  congrArg Subtype.val (D.injective_map p (D.map_coord (D.map_mem_closedCell v)))

/-- The coordinate of the centre of a cell is `0`. -/
@[simp]
theorem coord_center (p : P) : D.coord p (D.center p) = 0 := by
  rw [center_def, coord_map]

/-- A point of a smaller cell has a coordinate of norm `1`: it is a boundary point. -/
theorem norm_coord_eq_one {p q : P} (h : q < p) {x : X} (hx : x ∈ D.closedCell q) :
    ‖D.coord p x‖ = 1 := by
  have : x ∈ D.map p '' {v | ‖v.val‖ = 1} := by
    rw [D.image_sphere]
    exact mem_iUnion₂.2 ⟨q, h, hx⟩
  obtain ⟨v, hv, rfl⟩ := this
  rwa [D.coord_map]

/-- An open cell is disjoint from the smaller closed cells. -/
theorem disjoint_openCell_closedCell {p q : P} (h : q < p) :
    Disjoint (D.openCell p) (D.closedCell q) := by
  refine disjoint_left.2 fun x hx hq ↦ ?_
  obtain ⟨v, hv, rfl⟩ := D.mem_openCell_iff.1 hx
  exact hv.ne (D.coord_map v ▸ D.norm_coord_eq_one h hq)

/-- For a well-founded order on the cells, every point of a closed cell lies in an open cell of the
decomposition below it. The cell is unique, by `eq_of_mem_openCell`. -/
theorem exists_mem_openCell [WellFoundedLT P] {p : P} {x : X} (hx : x ∈ D.closedCell p) :
    ∃ q ≤ p, x ∈ D.openCell q := by
  induction p using WellFoundedLT.induction with
  | ind p ih =>
  obtain ⟨v, rfl⟩ := D.mem_closedCell_iff.1 hx
  obtain h | h := (mem_closedBall_zero_iff.1 v.property).lt_or_eq
  · exact ⟨p, le_rfl, D.map_mem_openCell_iff.2 h⟩
  · obtain ⟨q, hq, hxq⟩ := D.exists_lt_map_mem_closedCell h
    obtain ⟨r, hr, hxr⟩ := ih q hq hxq
    exact ⟨r, hr.trans hq.le, hxr⟩

/-- For a well-founded order on the cells, the order is inclusion of closed cells. -/
@[simp]
theorem closedCell_subset_closedCell_iff [WellFoundedLT P] {p q : P} :
    D.closedCell p ⊆ D.closedCell q ↔ p ≤ q := by
  refine ⟨fun h ↦ ?_, D.closedCell_mono⟩
  have h0 := D.center_mem_openCell p
  obtain ⟨r, hr, hx⟩ := D.exists_mem_openCell (h (D.openCell_subset_closedCell p h0))
  exact D.eq_of_mem_openCell h0 hx ▸ hr

/-- A closed cell modelled on a proper normed space is compact. -/
theorem isCompact_closedCell (p : P) [ProperSpace (E p)] : IsCompact (D.closedCell p) :=
  isCompact_range (D.continuous_map p)

include D in
/-- A space with a finite regular cell decomposition into unit balls of proper normed spaces is
compact. -/
theorem compactSpace [Finite P] [∀ p, ProperSpace (E p)] : CompactSpace X := by
  refine ⟨?_⟩
  rw [← D.iUnion_range]
  exact isCompact_iUnion fun p ↦ D.isCompact_closedCell p

/-- In a Hausdorff space, the coordinates of a cell modelled on a proper normed space are
continuous on the closed cell. -/
theorem continuousOn_coord [T2Space X] (p : P) [ProperSpace (E p)] :
    ContinuousOn (D.coord p) (D.closedCell p) := by
  have hf := (D.continuous_map p).isClosedEmbedding (D.injective_map p)
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtypeVal.comp
    (hf.isEmbedding.continuous_iff.2
      (continuous_subtypeVal.congr fun x ↦ (D.map_coord x.property).symm))

end RegularCellDecomposition

end TauCeti
