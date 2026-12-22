/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.Topology.Triangulable.Basic
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.List.Sort
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

/-!
# Regular cell decompositions are triangulated by their order complex

A *regular cell decomposition* of a space `X` cuts `X` into closed cells, each an embedded closed
unit ball of a normed space, whose open cells are disjoint and such that the boundary sphere of
every cell is a union of smaller cells. The cells are indexed by a partial order `P`, the order
being inclusion of closed cells (`TauCeti.RegularCellDecomposition.cell_subset_cell_iff`). For
instance a finite graph on a closed surface whose complementary regions are open discs with
embedded boundary circles gives such a decomposition into points, arcs and discs.

In comparison with Mathlib's `Topology.CWComplex`, a cell is the unit ball of an arbitrary normed
space, its characteristic map is injective on the closed ball, and its boundary is a union of closed
cells. The weak topology is not assumed, since only finite decompositions are triangulated here.

This file proves that a finite regular cell decomposition of a Hausdorff space `X` is triangulated
by the order complex of `P`, whose simplices are the chains of cells
(`TauCeti.RegularCellDecomposition.realizationHomeomorph`). This is the barycentric subdivision of
the decomposition: the vertex `p` goes to the centre of the cell `p`, and the chains with largest
element at most `p` triangulate the closed cell `p`
(`TauCeti.RegularCellDecomposition.realizationHomeomorph_mem_cell_iff`), so that every union of
closed cells is a subcomplex. In particular `X` is triangulable.

The homeomorphism is built by coning. On a chain `p₀ < ⋯ < pₖ`, the point with weights `wᵢ` is
found by first taking the point `y` of the boundary of the cell `pₖ` with weights `w₀, …, wₖ₋₁`,
and then moving `y` along the radius of the cell `pₖ` towards the centre, to the distance
`(w₀ + ⋯ + wₖ₋₁) / (w₀ + ⋯ + wₖ)` from it. This is unchanged when the weights are scaled, so the
weights never need to be normalized, and it is unchanged when a cell of weight `0` is left out, so
the definitions on different chains agree.

## Main definitions

* `TauCeti.RegularCellDecomposition`: a regular cell decomposition indexed by a partial order.
* `TauCeti.RegularCellDecomposition.cell`, `TauCeti.RegularCellDecomposition.openCell`: its closed
  and open cells.
* `TauCeti.RegularCellDecomposition.realizationHomeomorph`: the homeomorphism from the realization
  of the order complex to `X`.

## Main results

* `TauCeti.RegularCellDecomposition.cell_subset_cell_iff`: `p ≤ q` if and only if the closed cell
  `p` lies in the closed cell `q`.
* `TauCeti.RegularCellDecomposition.realizationHomeomorph_vertex`: the vertex `p` goes to the
  centre of the cell `p`.
* `TauCeti.RegularCellDecomposition.realizationHomeomorph_mem_openCell_iff`,
  `TauCeti.RegularCellDecomposition.realizationHomeomorph_mem_cell_iff`: the points of the
  realization lying over an open and over a closed cell.
* `TauCeti.RegularCellDecomposition.isTriangulable`: a Hausdorff space with a finite regular cell
  decomposition is triangulable.
-/

public section

noncomputable section

open Metric Set

universe u v w

namespace TauCeti

/-- A **regular cell decomposition** of a space `X`, with cells indexed by a partial order `P`. The
closed cell `p` is the image of the closed unit ball of the normed space `E p` under a map that is
continuous and injective on it; the open cells are disjoint, the boundary sphere of the cell `p` is
carried onto the union of the closed cells `q < p`, and the closed cells cover `X`. -/
structure RegularCellDecomposition (P : Type*) [PartialOrder P] (E : P → Type*)
    [∀ p, NormedAddCommGroup (E p)] (X : Type*) [TopologicalSpace X] where
  /-- The characteristic map of a cell. Only its values on the closed unit ball matter. -/
  map (p : P) : E p → X
  /-- The characteristic maps are continuous on the closed unit ball. -/
  continuousOn_map (p : P) : ContinuousOn (map p) (closedBall 0 1)
  /-- The characteristic maps are injective on the closed unit ball. -/
  injOn_map (p : P) : InjOn (map p) (closedBall 0 1)
  /-- Distinct open cells are disjoint. -/
  pairwise_disjoint_image_ball :
    Pairwise fun p q ↦ Disjoint (map p '' ball 0 1) (map q '' ball 0 1)
  /-- The boundary of a cell is the union of the smaller cells. -/
  image_sphere (p : P) : map p '' sphere 0 1 = ⋃ q < p, map q '' closedBall 0 1
  /-- The closed cells cover the space. -/
  iUnion_image_closedBall : ⋃ p, map p '' closedBall 0 1 = univ

namespace RegularCellDecomposition

variable {P : Type v} [PartialOrder P] {E : P → Type w} [∀ p, NormedAddCommGroup (E p)]
  {X : Type u} [TopologicalSpace X] (D : RegularCellDecomposition P E X)

/-- The closed cell `p`. -/
@[expose] def cell (p : P) : Set X := D.map p '' closedBall 0 1

/-- The open cell `p`. -/
@[expose] def openCell (p : P) : Set X := D.map p '' ball 0 1

/-- The characteristic map of `p` sends vectors of norm at most `1` into the closed cell `p`. -/
theorem map_mem_cell {p : P} {v : E p} (hv : ‖v‖ ≤ 1) : D.map p v ∈ D.cell p :=
  mem_image_of_mem _ (mem_closedBall_zero_iff.2 hv)

/-- A vector of norm at most `1` goes to the open cell exactly when its norm is less than `1`. -/
theorem map_mem_openCell_iff {p : P} {v : E p} (hv : ‖v‖ ≤ 1) :
    D.map p v ∈ D.openCell p ↔ ‖v‖ < 1 := by
  rw [openCell, (D.injOn_map p).mem_image_iff ball_subset_closedBall
    (mem_closedBall_zero_iff.2 hv), mem_ball_zero_iff]

/-- An open cell lies in its closed cell. -/
theorem openCell_subset_cell (p : P) : D.openCell p ⊆ D.cell p :=
  image_mono ball_subset_closedBall

/-- The closed cells cover the space. -/
theorem exists_mem_cell (x : X) : ∃ p, x ∈ D.cell p :=
  mem_iUnion.1 (D.iUnion_image_closedBall.symm ▸ mem_univ x)

/-- The characteristic map of `p` sends unit vectors into smaller cells. -/
theorem exists_lt_map_mem_cell {p : P} {v : E p} (hv : ‖v‖ = 1) :
    ∃ q < p, D.map p v ∈ D.cell q := by
  have h : D.map p v ∈ D.map p '' sphere 0 1 := mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hv)
  simpa [D.image_sphere, cell] using h

/-- The closed cell `p` lies in the closed cell `q` for `p ≤ q`. -/
theorem cell_mono {p q : P} (h : p ≤ q) : D.cell p ⊆ D.cell q := by
  obtain rfl | h := h.eq_or_lt
  · exact subset_rfl
  · calc
      D.cell p ⊆ ⋃ r < q, D.map r '' closedBall 0 1 :=
        subset_iUnion₂ (s := fun r (_ : r < q) ↦ D.map r '' closedBall 0 1) p h
      _ ⊆ D.cell q := D.image_sphere q ▸ image_mono sphere_subset_closedBall

/-- A point lies in at most one open cell. -/
theorem eq_of_mem_openCell {p q : P} {x : X} (hp : x ∈ D.openCell p) (hq : x ∈ D.openCell q) :
    p = q :=
  by_contra fun h ↦ (D.pairwise_disjoint_image_ball h).le_bot ⟨hp, hq⟩

open Classical in
/-- The coordinate of a point of the closed cell `p`, a vector of norm at most `1`: the inverse of
the characteristic map, extended by `0` outside the cell. -/
def coord (p : P) (x : X) : E p :=
  if h : x ∈ D.cell p then h.choose else 0

/-- Cell coordinates have norm at most `1`. -/
theorem norm_coord_le (p : P) (x : X) : ‖D.coord p x‖ ≤ 1 := by
  rw [coord]
  split_ifs with h
  · exact mem_closedBall_zero_iff.1 h.choose_spec.1
  · simp

/-- The characteristic map recovers a point of the cell from its coordinate. -/
@[simp]
theorem map_coord {p : P} {x : X} (h : x ∈ D.cell p) : D.map p (D.coord p x) = x := by
  rw [coord, dite_eq_left h]
  exact h.choose_spec.2

/-- The coordinate of the image of a vector of norm at most `1` is that vector. -/
@[simp]
theorem coord_map {p : P} {v : E p} (hv : ‖v‖ ≤ 1) : D.coord p (D.map p v) = v :=
  D.injOn_map p (mem_closedBall_zero_iff.2 (D.norm_coord_le p _))
    (mem_closedBall_zero_iff.2 hv) (D.map_coord (D.map_mem_cell hv))

/-- A point of a smaller cell has a coordinate of norm `1`: it is a boundary point. -/
theorem norm_coord_eq_one {p q : P} (h : q < p) {x : X} (hx : x ∈ D.cell q) :
    ‖D.coord p x‖ = 1 := by
  have : x ∈ D.map p '' sphere 0 1 := by
    rw [D.image_sphere]
    exact mem_iUnion₂.2 ⟨q, h, hx⟩
  obtain ⟨v, hv, rfl⟩ := this
  rw [mem_sphere_zero_iff_norm] at hv
  rw [D.coord_map hv.le, hv]

/-- An open cell is disjoint from the smaller closed cells. -/
theorem disjoint_openCell_cell {p q : P} (h : q < p) : Disjoint (D.openCell p) (D.cell q) := by
  refine disjoint_left.2 fun x hx hq ↦ ?_
  have hv := (D.map_mem_openCell_iff (D.norm_coord_le p x)).1
    ((D.map_coord (D.openCell_subset_cell p hx)).symm ▸ hx)
  exact hv.ne (D.norm_coord_eq_one h hq)

/-- Every point of a closed cell lies in an open cell of the decomposition below it. The
cell is unique, by `eq_of_mem_openCell`. -/
theorem exists_mem_openCell [WellFoundedLT P] {p : P} {x : X} (hx : x ∈ D.cell p) :
    ∃ q ≤ p, x ∈ D.openCell q := by
  induction p using WellFoundedLT.induction with
  | ind p ih =>
  obtain h | h := (D.norm_coord_le p x).lt_or_eq
  · exact ⟨p, le_rfl, D.map_coord hx ▸ (D.map_mem_openCell_iff (D.norm_coord_le p x)).2 h⟩
  · obtain ⟨q, hq, hxq⟩ := D.exists_lt_map_mem_cell h
    rw [D.map_coord hx] at hxq
    obtain ⟨r, hr, hxr⟩ := ih q hq hxq
    exact ⟨r, hr.trans hq.le, hxr⟩

/-- The order on the cells is inclusion of closed cells. -/
theorem cell_subset_cell_iff [WellFoundedLT P] {p q : P} : D.cell p ⊆ D.cell q ↔ p ≤ q := by
  refine ⟨fun h ↦ ?_, D.cell_mono⟩
  have h0 : D.map p 0 ∈ D.openCell p := (D.map_mem_openCell_iff (by simp)).2 (by simp)
  obtain ⟨r, hr, hx⟩ := D.exists_mem_openCell (h (D.openCell_subset_cell p h0))
  exact D.eq_of_mem_openCell h0 hx ▸ hr

/-- A closed cell is compact. -/
theorem isCompact_cell [∀ p, ProperSpace (E p)] (p : P) : IsCompact (D.cell p) :=
  (isCompact_closedBall 0 1).image_of_continuousOn (D.continuousOn_map p)

/-- Cell coordinates are continuous on the closed cell. -/
theorem continuousOn_coord [∀ p, ProperSpace (E p)] [T2Space X] (p : P) :
    ContinuousOn (D.coord p) (D.cell p) := by
  have hc := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : E p) 1)
  let f : closedBall (0 : E p) 1 → X := fun v ↦ D.map p v
  have hf : Topology.IsClosedEmbedding f :=
    (D.continuousOn_map p).domRestrict.isClosedEmbedding fun v w h ↦
      Subtype.ext (D.injOn_map p v.property w.property h)
  have hr (x : D.cell p) : f ⟨D.coord p x, mem_closedBall_zero_iff.2 (D.norm_coord_le p x)⟩ = x :=
    D.map_coord x.property
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtypeVal.comp
    (hf.isEmbedding.continuous_iff.2 (continuous_subtypeVal.congr fun x ↦ (hr x).symm))

/-! ### The point of a decreasing list of weighted cells -/
variable [∀ p, NormedSpace ℝ (E p)]

section
variable [Nonempty X]

/-- The point with weights `w` in the simplex of a decreasing list of cells: cone the point of the
tail from the centre of the first cell. Only the ratios of the weights matter. The value on the
empty list is never used. -/
private def flagPoint : List P → (P → ℝ) → X
  | [], _ => Classical.arbitrary X
  | p :: l, w =>
    D.map p (((l.map w).sum / (w p + (l.map w).sum)) • D.coord p (flagPoint l w))

private theorem flagPoint_cons (p : P) (l : List P) (w : P → ℝ) : D.flagPoint (p :: l) w =
    D.map p (((l.map w).sum / (w p + (l.map w).sum)) • D.coord p (D.flagPoint l w)) :=
  (rfl)

variable {w w' : P → ℝ} {l l' : List P} {p : P}

omit [PartialOrder P] in
private theorem sum_nonneg (hw : 0 ≤ w) (l : List P) : 0 ≤ (l.map w).sum :=
  List.sum_nonneg (by simpa using fun a _ ↦ hw a)

omit [PartialOrder P] in
private theorem ratio_mem (hw : 0 ≤ w) (p : P) (l : List P) :
    (l.map w).sum / (w p + (l.map w).sum) ∈ Icc (0 : ℝ) 1 :=
  have h := sum_nonneg hw l
  ⟨div_nonneg h (add_nonneg (hw p) h), div_le_one_of_le₀ (le_add_of_nonneg_left (hw p))
    (add_nonneg (hw p) h)⟩

omit [Nonempty X] in
private theorem norm_smul_coord_le (hw : 0 ≤ w) (p : P) (l : List P) (x : X) :
    ‖((l.map w).sum / (w p + (l.map w).sum)) • D.coord p x‖ ≤
      (l.map w).sum / (w p + (l.map w).sum) := by
  rw [norm_smul, Real.norm_of_nonneg (ratio_mem hw p l).1]
  exact mul_le_of_le_one_right (ratio_mem hw p l).1 (D.norm_coord_le p x)

private theorem flagPoint_cons_mem_cell (hw : 0 ≤ w) : D.flagPoint (p :: l) w ∈ D.cell p :=
  D.map_mem_cell ((D.norm_smul_coord_le hw p l _).trans (ratio_mem hw p l).2)

/-- A nonempty tail of a decreasing list gives a point of a cell smaller than the first one. -/
private theorem exists_lt_flagPoint_mem_cell (hl : (p :: l).Pairwise (· > ·)) (hw : 0 ≤ w)
    (h : l ≠ []) : ∃ q < p, D.flagPoint l w ∈ D.cell q := by
  obtain ⟨q, l, rfl⟩ := List.exists_cons_of_ne_nil h
  exact ⟨q, (List.pairwise_cons.1 hl).1 q (by simp), D.flagPoint_cons_mem_cell hw⟩

omit [PartialOrder P] in
private theorem ne_nil_of_sum_pos (h : 0 < (l.map w).sum) : l ≠ [] := by
  rintro rfl
  simp at h

omit [PartialOrder P] in
private theorem sum_pos_of_ne_nil (hpos : ∀ q ∈ l, 0 < w q) (h : l ≠ []) : 0 < (l.map w).sum :=
  List.sum_pos _ (by simpa using hpos) (by simpa using h)

omit [PartialOrder P] in
/-- The ratio is positive exactly when the tail is nonempty. -/
private theorem ratio_pos_iff (hpos : ∀ q ∈ p :: l, 0 < w q) :
    0 < (l.map w).sum / (w p + (l.map w).sum) ↔ l ≠ [] := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro h rfl
    simp at h
  · have hs := sum_pos_of_ne_nil (fun q hq ↦ hpos q (List.mem_cons_of_mem _ hq)) h
    exact div_pos hs (add_pos (hpos p (by simp)) hs)

private theorem coord_flagPoint_cons (hw : 0 ≤ w) : D.coord p (D.flagPoint (p :: l) w) =
    ((l.map w).sum / (w p + (l.map w).sum)) • D.coord p (D.flagPoint l w) :=
  D.coord_map ((D.norm_smul_coord_le hw p l _).trans (ratio_mem hw p l).2)

private theorem norm_coord_flagPoint_cons (hl : (p :: l).Pairwise (· > ·)) (hw : 0 ≤ w) :
    ‖D.coord p (D.flagPoint (p :: l) w)‖ = (l.map w).sum / (w p + (l.map w).sum) := by
  rw [D.coord_flagPoint_cons hw, norm_smul, Real.norm_of_nonneg (ratio_mem hw p l).1]
  obtain rfl | h := eq_or_ne l []
  · simp
  · obtain ⟨q, hq, hmem⟩ := D.exists_lt_flagPoint_mem_cell hl hw h
    rw [D.norm_coord_eq_one hq hmem, mul_one]

/-- If the first cell has positive weight, the point lies in its open cell. -/
private theorem flagPoint_cons_mem_openCell (hw : 0 ≤ w) (hp : 0 < w p) :
    D.flagPoint (p :: l) w ∈ D.openCell p := by
  have h := sum_nonneg hw l
  refine (D.map_mem_openCell_iff
    ((D.norm_smul_coord_le hw p l _).trans (ratio_mem hw p l).2)).2 ?_
  exact (D.norm_smul_coord_le hw p l _).trans_lt
    ((div_lt_one (add_pos_of_pos_of_nonneg hp h)).2 (lt_add_of_pos_left _ hp))

/-- Scaling the weights does not move the point. -/
private theorem flagPoint_congr {c : ℝ} (hc : c ≠ 0) (h : ∀ p ∈ l, w p = c * w' p) :
    D.flagPoint l w = D.flagPoint l w' := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hs : (l.map w).sum = c * (l.map w').sum := by
      rw [← List.sum_map_mul_left, List.map_congr_left fun q hq ↦ h q (by simp [hq])]
    rw [flagPoint_cons, flagPoint_cons, ih fun q hq ↦ h q (by simp [hq]), hs, h p (by simp),
      ← mul_add, mul_div_mul_left _ _ hc]

open Classical in
/-- Cells of weight `0` can be left out. -/
private theorem flagPoint_filter (hl : l.Pairwise (· > ·)) (hw : 0 ≤ w) (hs : 0 < (l.map w).sum) :
    D.flagPoint (l.filter (w · ≠ 0)) w = D.flagPoint l w := by
  have hsum (l : List P) : ((l.filter (w · ≠ 0)).map w).sum = (l.map w).sum := by
    induction l with
    | nil => simp
    | cons q l ih => by_cases hq : w q = 0 <;> simp_all
  induction l with
  | nil => simp
  | cons p l ih =>
    have hl' := (List.pairwise_cons.1 hl).2
    by_cases hp : w p = 0
    · have hs' : 0 < (l.map w).sum := by simpa [hp] using hs
      obtain ⟨q, hq, hmem⟩ := D.exists_lt_flagPoint_mem_cell hl hw (ne_nil_of_sum_pos hs')
      rw [List.filter_cons_of_neg (by simpa using hp), ih hl' hs', flagPoint_cons, hp, zero_add,
        div_self hs'.ne', one_smul, D.map_coord (D.cell_mono hq.le hmem)]
    · rw [List.filter_cons_of_pos (by simpa using hp), flagPoint_cons, flagPoint_cons, hsum]
      obtain h0 | h0 := (sum_nonneg hw l).eq_or_lt
      · simp [← h0]
      · rw [ih hl' h0]

/-- The point depends continuously on the weights, wherever their sum is positive. -/
private theorem continuousOn_flagPoint [∀ p, ProperSpace (E p)] [T2Space X]
    (hl : l.Pairwise (· > ·)) :
    ContinuousOn (D.flagPoint l) {w | 0 ≤ w ∧ 0 < (l.map w).sum} := by
  have hsum (l : List P) : Continuous fun w : P → ℝ ↦ (l.map w).sum := by
    induction l with
    | nil => simpa using continuous_const
    | cons q l ih => simpa only [List.map_cons, List.sum_cons] using (continuous_apply q).fun_add ih
  induction l with
  | nil => simp
  | cons p l ih =>
    have hl' := (List.pairwise_cons.1 hl).2
    refine (D.continuousOn_map p).comp ?_ fun w hw ↦ mem_closedBall_zero_iff.2
      ((D.norm_smul_coord_le hw.1 p l _).trans (ratio_mem hw.1 p l).2)
    have hr : ContinuousOn (fun w : P → ℝ ↦ (l.map w).sum / (w p + (l.map w).sum))
        {w | 0 ≤ w ∧ 0 < ((p :: l).map w).sum} :=
      (hsum l).continuousOn.div ((continuous_apply p).add (hsum l)).continuousOn
        fun w hw ↦ by simpa using hw.2.ne'
    intro w hw
    obtain h0 | h0 := (sum_nonneg hw.1 l).eq_or_lt
    · -- At the vertex `p` the vector tends to `0`, since its norm is at most the ratio.
      rw [ContinuousWithinAt, ← h0, zero_div, zero_smul]
      refine squeeze_zero_norm' (Filter.eventually_of_mem self_mem_nhdsWithin fun w' hw' ↦
        D.norm_smul_coord_le hw'.1 p l _) ?_
      simpa [ContinuousWithinAt, ← h0] using hr w hw
    · have hnear : {w : P → ℝ | 0 ≤ w ∧ 0 < (l.map w).sum} ∈
          nhdsWithin w {w | 0 ≤ w ∧ 0 < ((p :: l).map w).sum} := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_const (hsum l)).mem_nhds h0)] with w' h h'
        exact ⟨h.1, h'⟩
      have hmaps : MapsTo (D.flagPoint l) {w | 0 ≤ w ∧ 0 < (l.map w).sum} (D.cell p) :=
        fun w hw ↦ by
          obtain ⟨q, hq, hmem⟩ :=
            D.exists_lt_flagPoint_mem_cell hl hw.1 (ne_nil_of_sum_pos hw.2)
          exact D.cell_mono hq.le hmem
      exact (hr w hw).smul ((((D.continuousOn_coord p).comp (ih hl') hmaps) w
        ⟨hw.1, h0⟩).mono_of_mem_nhdsWithin hnear)

/-- A point determines the flag of positive weights and the weights up to scale. -/
private theorem eq_of_flagPoint_eq (hl : l.Pairwise (· > ·)) (hl' : l'.Pairwise (· > ·))
    (hw : 0 ≤ w) (hw' : 0 ≤ w') (hpos : ∀ p ∈ l, 0 < w p) (hpos' : ∀ p ∈ l', 0 < w' p)
    (hne : l ≠ []) (hne' : l' ≠ []) (h : D.flagPoint l w = D.flagPoint l' w') :
    l = l' ∧ ∀ p ∈ l, w p / (l.map w).sum = w' p / (l'.map w').sum := by
  induction l generalizing l' with
  | nil => exact absurd rfl hne
  | cons p l ih =>
    obtain ⟨p', l', rfl⟩ := List.exists_cons_of_ne_nil hne'
    have hp := hpos p (by simp)
    have hp' := hpos' p' (by simp)
    obtain rfl : p = p' := D.eq_of_mem_openCell (D.flagPoint_cons_mem_openCell hw hp)
      (h ▸ D.flagPoint_cons_mem_openCell hw' hp')
    have hr := D.norm_coord_flagPoint_cons hl hw
    rw [h, D.norm_coord_flagPoint_cons hl' hw'] at hr
    have hs := sum_nonneg hw l
    have hs' := sum_nonneg hw' l'
    have hS : 0 < w p + (l.map w).sum := by positivity
    have hS' : 0 < w' p + (l'.map w').sum := by positivity
    have hhead : w p / (w p + (l.map w).sum) = w' p / (w' p + (l'.map w').sum) := by
      rw [div_eq_div_iff hS'.ne' hS.ne'] at hr
      rw [div_eq_div_iff hS.ne' hS'.ne']
      linarith
    have hnil : l ≠ [] ↔ l' ≠ [] := by rw [← ratio_pos_iff hpos, ← hr, ratio_pos_iff hpos']
    obtain rfl | hln := eq_or_ne l []
    · obtain rfl : l' = [] := by simpa using hnil
      simpa using hhead
    · have hln' := hnil.1 hln
      have hsp := sum_pos_of_ne_nil (fun q hq ↦ hpos q (List.mem_cons_of_mem _ hq)) hln
      have hsp' := sum_pos_of_ne_nil (fun q hq ↦ hpos' q (List.mem_cons_of_mem _ hq)) hln'
      obtain ⟨q, hq, hmem⟩ := D.exists_lt_flagPoint_mem_cell hl hw hln
      obtain ⟨q', hq', hmem'⟩ := D.exists_lt_flagPoint_mem_cell hl' hw' hln'
      have hc := congrArg (D.coord p) h
      rw [D.coord_flagPoint_cons hw, D.coord_flagPoint_cons hw', hr] at hc
      have hc := smul_right_injective (E p) (div_pos hsp hS).ne' hc
      have htail : D.flagPoint l w = D.flagPoint l' w' := by
        rw [← D.map_coord (D.cell_mono hq.le hmem), hc, D.map_coord (D.cell_mono hq'.le hmem')]
      obtain ⟨rfl, hrat⟩ := ih (List.pairwise_cons.1 hl).2 (List.pairwise_cons.1 hl').2
        (fun q hq ↦ hpos q (by simp [hq])) (fun q hq ↦ hpos' q (by simp [hq])) hln hln' htail
      refine ⟨rfl, fun q hq ↦ ?_⟩
      obtain rfl | hq := List.mem_cons.1 hq
      · simpa using hhead
      · rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
          ← div_mul_div_cancel₀ hsp.ne', hrat q hq, ← hr, div_mul_div_cancel₀ hsp'.ne']

/-- Every point of the closed cell `p` comes from a flag of cells below `p`. -/
private theorem exists_flagPoint_eq [WellFoundedLT P] {x : X} (hx : x ∈ D.cell p) :
    ∃ (l : List P) (w : P → ℝ), l.Pairwise (· > ·) ∧ 0 ≤ w ∧ (∀ q, q ∈ l ↔ w q ≠ 0) ∧
      (l.map w).sum = 1 ∧ (∀ q ∈ l, q ≤ p) ∧ D.flagPoint l w = x := by
  classical
  induction p using WellFoundedLT.induction generalizing x with
  | ind p ih =>
  set v := D.coord p x with hv
  obtain h1 | h1 := (D.norm_coord_le p x).eq_or_lt
  · obtain ⟨q, hq, hxq⟩ := D.exists_lt_map_mem_cell h1
    rw [D.map_coord hx] at hxq
    obtain ⟨l, w, hl, hw, hm, hs, hle, hf⟩ := ih q hq hxq
    exact ⟨l, w, hl, hw, hm, hs, fun r hr ↦ (hle r hr).trans hq.le, hf⟩
  obtain h0 | h0 := eq_or_ne v 0
  · refine ⟨[p], Pi.single p 1, by simp, Pi.single_nonneg.2 zero_le_one, fun q ↦ ?_, by simp,
      by simp, ?_⟩
    · simp [Pi.single_apply]
    · rw [flagPoint_cons, List.map_nil, List.sum_nil, zero_div, zero_smul, ← h0, hv,
        D.map_coord hx]
  · have hn : 0 < ‖v‖ := norm_pos_iff.2 h0
    have hu : ‖(‖v‖⁻¹ • v)‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    obtain ⟨q, hq, hyq⟩ := D.exists_lt_map_mem_cell hu
    obtain ⟨l, w, hl, hw, hm, hs, hle, hf⟩ := ih q hq hyq
    have hlt : ∀ r ∈ l, r < p := fun r hr ↦ (hle r hr).trans_lt hq
    have hwp : w p = 0 := by
      by_contra h
      exact lt_irrefl p (hlt p ((hm p).2 h))
    set w' : P → ℝ := fun r ↦ if r = p then 1 - ‖v‖ else ‖v‖ * w r with hw'
    have hpp : w' p = 1 - ‖v‖ := by simp [hw']
    have hwl : ∀ r ∈ l, w' r = ‖v‖ * w r := fun r hr ↦ by simp [hw', (hlt r hr).ne]
    have hsl : (l.map w').sum = ‖v‖ := by
      rw [List.map_congr_left hwl, List.sum_map_mul_left, hs, mul_one]
    refine ⟨p :: l, w', List.pairwise_cons.2 ⟨hlt, hl⟩, fun r ↦ ?_, fun r ↦ ?_, ?_, ?_, ?_⟩
    · by_cases hr : r = p
      · subst hr; rw [hpp]; exact (sub_pos.2 h1).le
      · simpa [hw', hr] using mul_nonneg hn.le (hw r)
    · by_cases hr : r = p
      · subst hr; simpa [hpp] using (sub_pos.2 h1).ne'
      · simp [hw', hr, hm, hn.ne']
    · simp [hpp, hsl]
    · simpa using fun r hr ↦ (hlt r hr).le
    · rw [flagPoint_cons, D.flagPoint_congr hn.ne' hwl, hf, D.coord_map hu.le, hsl, hpp,
        sub_add_cancel, div_one, smul_inv_smul₀ hn.ne', hv, D.map_coord hx]

end

/-! ### The homeomorphism from the order complex -/

open _root_.AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

omit [∀ p, NormedAddCommGroup (E p)] [TopologicalSpace X] [∀ p, NormedSpace ℝ (E p)] in
/-- A finite chain can be listed in decreasing order. -/
private theorem exists_pairwise_gt_of_isChain (σ : Finset P)
    (hσ : IsChain (· ≤ ·) (σ : Set P)) :
    ∃ l : List P, l.Pairwise (· > ·) ∧ ∀ p, p ∈ l ↔ p ∈ σ := by
  classical
  induction σ using Finset.strongInduction with
  | H σ ih =>
  obtain rfl | hne := σ.eq_empty_or_nonempty
  · exact ⟨[], by simp⟩
  · obtain ⟨m, hm⟩ := σ.exists_maximal hne
    obtain ⟨l, hl, hmem⟩ := ih _ (Finset.erase_ssubset hm.prop)
      (hσ.mono (by exact_mod_cast Finset.erase_subset m σ))
    refine ⟨m :: l, List.pairwise_cons.2 ⟨fun p hp ↦ ?_, hl⟩, fun p ↦ ?_⟩
    · obtain ⟨hpm, hp⟩ := Finset.mem_erase.1 ((hmem p).1 hp)
      exact ((hσ.total hp hm.prop).elim id (hm.le_of_ge hp)).lt_of_ne hpm
    · rw [List.mem_cons, hmem, Finset.mem_erase]
      grind [hm.prop]

/-- The map from the realization of the order complex: a point goes to the point of its flag of
cells of positive weight. -/
private def realizationMap (x : Realization (orderComplex P)) : X :=
  have : Nonempty X := ⟨D.map (support_nonempty _ x).choose 0⟩
  D.flagPoint (exists_pairwise_gt_of_isChain x.val.support
    (mem_orderComplex_iff.1 (support_mem _ x)).2).choose x.val

omit [∀ p, NormedAddCommGroup (E p)] [TopologicalSpace X] [∀ p, NormedSpace ℝ (E p)] in
private theorem sum_map_eq_one (x : Realization (orderComplex P)) {l : List P}
    (hl : l.Pairwise (· > ·)) (h : ∀ p, x.val p ≠ 0 → p ∈ l) : (l.map x.val).sum = 1 := by
  classical
  rw [← List.sum_toFinset _ (hl.imp fun h ↦ h.ne')]
  exact Realization.sum_eq_one_of_support_subset _ x fun p hp ↦ by
    simpa using h p (Finsupp.mem_support_iff.1 hp)

/-- The map can be computed on any decreasing list containing the support of the point. -/
private theorem realizationMap_eq_flagPoint [Nonempty X] (x : Realization (orderComplex P))
    {l : List P} (hl : l.Pairwise (· > ·)) (h : ∀ p, x.val p ≠ 0 → p ∈ l) :
    D.realizationMap x = D.flagPoint l x.val := by
  classical
  rw [← D.flagPoint_filter hl (Realization.nonneg _ x) (by simp [sum_map_eq_one x hl h])]
  have hc := (exists_pairwise_gt_of_isChain x.val.support
    (mem_orderComplex_iff.1 (support_mem _ x)).2).choose_spec
  refine congrArg (D.flagPoint · x.val) (hc.1.eq_of_mem_iff (hl.filter _) fun p ↦ ?_)
  rw [hc.2, List.mem_filter, Finsupp.mem_support_iff]
  simpa using h p

private theorem realizationMap_vertex (p : P) :
    D.realizationMap (vertex (orderComplex P) p) = D.map p 0 := by
  classical
  have : Nonempty X := ⟨D.map p 0⟩
  rw [D.realizationMap_eq_flagPoint (l := [p]) _ (by simp) (by simp [Finsupp.single_apply])]
  simp [flagPoint_cons]

private theorem realizationMap_mem_openCell_iff {x : Realization (orderComplex P)} {p : P} :
    D.realizationMap x ∈ D.openCell p ↔ IsGreatest {q | x.val q ≠ 0} p := by
  have key {q : P} (hq : IsGreatest {q | x.val q ≠ 0} q) : D.realizationMap x ∈ D.openCell q := by
    have : Nonempty X := ⟨D.map q 0⟩
    obtain ⟨l, hl, hmem⟩ := exists_pairwise_gt_of_isChain x.val.support
      (mem_orderComplex_iff.1 (support_mem _ x)).2
    simp only [Finsupp.mem_support_iff] at hmem
    rw [D.realizationMap_eq_flagPoint x hl fun p ↦ (hmem p).2]
    obtain ⟨r, l, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ((hmem q).2 hq.1))
    obtain rfl : r = q := by
      refine (hq.2 ((hmem r).1 (by simp))).antisymm ?_
      obtain rfl | h := List.mem_cons.1 ((hmem q).2 hq.1)
      · exact le_rfl
      · exact ((List.pairwise_cons.1 hl).1 q h).le
    exact D.flagPoint_cons_mem_openCell (Realization.nonneg _ x)
      ((Realization.nonneg _ x r).lt_of_ne' hq.1)
  refine ⟨fun h ↦ ?_, key⟩
  have hx := mem_orderComplex_iff.1 (support_mem _ x)
  obtain ⟨q, hq⟩ := x.val.support.exists_maximal hx.1
  have hq' : IsGreatest {q | x.val q ≠ 0} q :=
    ⟨Finsupp.mem_support_iff.1 hq.prop, fun r hr ↦
      (hx.2.total (Finsupp.mem_support_iff.2 hr) hq.prop).elim id
        (hq.le_of_ge (Finsupp.mem_support_iff.2 hr))⟩
  exact D.eq_of_mem_openCell h (key hq') ▸ hq'

private theorem realizationMap_mem_cell_iff [WellFoundedLT P]
    {x : Realization (orderComplex P)} {p : P} :
    D.realizationMap x ∈ D.cell p ↔ ∀ q, x.val q ≠ 0 → q ≤ p := by
  refine ⟨fun h q hq ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨r, hr, hx⟩ := D.exists_mem_openCell h
    exact (D.realizationMap_mem_openCell_iff.1 hx |>.2 hq).trans hr
  · have hx := mem_orderComplex_iff.1 (support_mem _ x)
    obtain ⟨q, hq⟩ := x.val.support.exists_maximal hx.1
    have hq0 := Finsupp.mem_support_iff.1 hq.prop
    refine D.cell_mono (h q hq0) (D.openCell_subset_cell q
      (D.realizationMap_mem_openCell_iff.2 ⟨hq0, fun r hr ↦ ?_⟩))
    exact (hx.2.total (Finsupp.mem_support_iff.2 hr) hq.prop).elim id
      (hq.le_of_ge (Finsupp.mem_support_iff.2 hr))

private theorem continuous_realizationMap [∀ p, ProperSpace (E p)] [T2Space X] :
    Continuous D.realizationMap := by
  refine continuous_iff_faceInclusion.2 fun σ ↦ ?_
  obtain ⟨hne, hσ⟩ := mem_orderComplex_iff.1 σ.property
  have : Nonempty X := ⟨D.map hne.choose 0⟩
  obtain ⟨l, hl, hmem⟩ := exists_pairwise_gt_of_isChain σ.val hσ
  have hsub (y : StandardSimplex σ.val) (p : P) (hp : (faceInclusion _ σ y).val p ≠ 0) : p ∈ l :=
    (hmem p).2 (StandardSimplex.support_subset y (by simpa using hp))
  have hcomp : D.realizationMap ∘ faceInclusion _ σ =
      D.flagPoint l ∘ fun y : StandardSimplex σ.val ↦ (y.val : P → ℝ) := by
    ext y
    simp [D.realizationMap_eq_flagPoint _ hl (hsub y)]
  rw [hcomp]
  refine (D.continuousOn_flagPoint hl).comp_continuous continuous_induced_dom fun y ↦ ?_
  rw [← faceInclusion_val (orderComplex P) σ y]
  exact ⟨Realization.nonneg _ _, zero_lt_one.trans_eq (sum_map_eq_one _ hl (hsub y)).symm⟩

private theorem injective_realizationMap : Function.Injective D.realizationMap := by
  intro x y h
  have : Nonempty X := ⟨D.realizationMap x⟩
  have hlist (x : Realization (orderComplex P)) : ∃ l : List P, l.Pairwise (· > ·) ∧ l ≠ [] ∧
      (∀ p, p ∈ l ↔ x.val p ≠ 0) ∧ ∀ p ∈ l, 0 < x.val p := by
    obtain ⟨l, hl, hmem⟩ := exists_pairwise_gt_of_isChain x.val.support
      (mem_orderComplex_iff.1 (support_mem _ x)).2
    simp only [Finsupp.mem_support_iff] at hmem
    obtain ⟨p, hp⟩ := support_nonempty _ x
    exact ⟨l, hl, List.ne_nil_of_mem ((hmem p).2 (Finsupp.mem_support_iff.1 hp)), hmem,
      fun p hp ↦ (Realization.nonneg _ x p).lt_of_ne' ((hmem p).1 hp)⟩
  obtain ⟨l, hl, hne, hmem, hpos⟩ := hlist x
  obtain ⟨l', hl', hne', hmem', hpos'⟩ := hlist y
  rw [D.realizationMap_eq_flagPoint x hl fun p ↦ (hmem p).2,
    D.realizationMap_eq_flagPoint y hl' fun p ↦ (hmem' p).2] at h
  obtain ⟨rfl, hw⟩ := D.eq_of_flagPoint_eq hl hl' (Realization.nonneg _ x)
    (Realization.nonneg _ y) hpos hpos' hne hne' h
  rw [sum_map_eq_one x hl fun p ↦ (hmem p).2, sum_map_eq_one y hl' fun p ↦ (hmem' p).2] at hw
  refine Subtype.ext (Finsupp.ext fun p ↦ ?_)
  by_cases hp : p ∈ l
  · simpa using hw p hp
  · rw [not_not.1 (mt (hmem p).2 hp), not_not.1 (mt (hmem' p).2 hp)]

private theorem surjective_realizationMap [WellFoundedLT P] :
    Function.Surjective D.realizationMap := by
  classical
  intro x
  have : Nonempty X := ⟨x⟩
  obtain ⟨p, hp⟩ := D.exists_mem_cell x
  obtain ⟨l, w, hl, hw, hmem, hs, -, rfl⟩ := D.exists_flagPoint_eq hp
  let y : P →₀ ℝ := Finsupp.onFinset l.toFinset w fun q hq ↦ by simpa using (hmem q).2 hq
  have hsupp : y.support ⊆ l.toFinset := Finsupp.support_onFinset_subset
  have hne : l ≠ [] := by
    rintro rfl
    simp at hs
  have hchain : IsChain (· ≤ ·) (l.toFinset : Set P) := by
    intro a ha b hb hab
    simp only [List.coe_toFinset, mem_ofPred_eq] at ha hb
    have : Std.Symm fun a b : P ↦ a ≤ b ∨ b ≤ a := ⟨fun _ _ h ↦ h.symm⟩
    exact (hl.imp (S := fun a b ↦ a ≤ b ∨ b ≤ a) fun h ↦ Or.inr h.le).forall ha hb hab
  have hy : y ∈ (standardGeometricComplex (orderComplex P)).space := by
    refine mem_realization_iff.2 ⟨l.toFinset, mem_orderComplex_iff.2
      ⟨List.toFinset_nonempty_iff _ |>.2 hne, hchain⟩, ?_⟩
    rw [Finset.coe_image]
    refine mem_standardSimplex_iff.2 ⟨hw, ?_, hsupp⟩
    rw [Finsupp.sum_of_support_subset _ hsupp _ (by simp),
      List.sum_toFinset _ (hl.imp fun h ↦ h.ne')]
    exact hs
  exact ⟨⟨y, hy⟩, D.realizationMap_eq_flagPoint ⟨y, hy⟩ hl fun q ↦ (hmem q).2⟩

/-- **A finite regular cell decomposition is triangulated by the order complex of its cells**: the
realization of the complex of chains of cells is homeomorphic to the space. On the simplex of a
chain it is the iterated cone from the centres of the cells of the chain. -/
def realizationHomeomorph [Finite P] [∀ p, ProperSpace (E p)] [T2Space X] :
    Realization (orderComplex P) ≃ₜ X :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨D.injective_realizationMap, D.surjective_realizationMap⟩)
    D.continuous_realizationMap

/-- The vertex `p` goes to the centre of the cell `p`. -/
@[simp]
theorem realizationHomeomorph_vertex [Finite P] [∀ p, ProperSpace (E p)] [T2Space X] (p : P) :
    D.realizationHomeomorph (vertex (orderComplex P) p) = D.map p 0 :=
  D.realizationMap_vertex p

/-- A point of the realization lies over the open cell `p` exactly when `p` is the largest cell at
which it has a nonzero barycentric coordinate. -/
theorem realizationHomeomorph_mem_openCell_iff [Finite P] [∀ p, ProperSpace (E p)] [T2Space X]
    {x : Realization (orderComplex P)} {p : P} :
    D.realizationHomeomorph x ∈ D.openCell p ↔ IsGreatest {q | x.val q ≠ 0} p :=
  D.realizationMap_mem_openCell_iff

/-- **The closed cell `p` is triangulated by the chains of cells below `p`.** A point of the
realization lies over the closed cell `p` exactly when its barycentric coordinates vanish outside
the cells `q ≤ p`. -/
theorem realizationHomeomorph_mem_cell_iff [Finite P] [∀ p, ProperSpace (E p)] [T2Space X]
    {x : Realization (orderComplex P)} {p : P} :
    D.realizationHomeomorph x ∈ D.cell p ↔ ∀ q, x.val q ≠ 0 → q ≤ p :=
  D.realizationMap_mem_cell_iff

include D in
/-- **A Hausdorff space with a finite regular cell decomposition is triangulable.** -/
theorem isTriangulable [Finite P] [∀ p, ProperSpace (E p)] [T2Space X] : IsTriangulable.{v} X :=
  (isTriangulable_iff X).2 ⟨P, orderComplex P, ⟨D.realizationHomeomorph⟩⟩

end RegularCellDecomposition

end TauCeti
