/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex.Basic
public import TauCeti.Topology.Triangulable.Basic
public import TauCeti.Topology.CWComplex.Regular.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.OrderComplex.Basic
import TauCeti.Topology.Triangulable.Vertices

/-!
# Regular cell decompositions are triangulated by their order complex

A regular cell decomposition of a space `X` (`TauCeti.RegularCellDecomposition`) cuts `X` into
closed cells, each the image of the closed unit ball of a normed space under a continuous injective
map, indexed by a partial order `P`, such that the boundary sphere of every cell is a union of
smaller cells.

This file proves that a finite regular cell decomposition of a Hausdorff space `X`, into unit balls
of proper (that is, finite-dimensional) normed spaces, is triangulated by the order complex of `P`,
whose simplices are the chains of cells
(`TauCeti.RegularCellDecomposition.realizationHomeomorph`). This is the barycentric subdivision of
the decomposition: the vertex `p` goes to the centre of the cell `p`, and the chains with largest
element at most `p` triangulate the closed cell `p`
(`TauCeti.RegularCellDecomposition.realizationHomeomorph_mem_closedCell_iff`), so that every
union of closed cells is a subcomplex. In particular `X` is triangulable.

The homeomorphism is built by coning. On a chain `p₀ < ⋯ < pₖ`, the point with weights `wᵢ` is
found by first taking the point `y` of the boundary of the cell `pₖ` with weights `w₀, …, wₖ₋₁`,
and then moving `y` along the radius of the cell `pₖ` towards the centre, to the distance
`(w₀ + ⋯ + wₖ₋₁) / (w₀ + ⋯ + wₖ)` from it. This is unchanged when the weights are scaled, so the
weights never need to be normalized, and it is unchanged when a cell of weight `0` is left out, so
the definitions on different chains agree.

## Main definitions

* `TauCeti.RegularCellDecomposition.realizationHomeomorph`: the homeomorphism from the realization
  of the order complex to `X`.

## Main results

* `TauCeti.RegularCellDecomposition.realizationHomeomorph_vertex`: the vertex `p` goes to the
  centre of the cell `p`.
* `TauCeti.RegularCellDecomposition.realizationHomeomorph_mem_openCell_iff`,
  `TauCeti.RegularCellDecomposition.realizationHomeomorph_mem_closedCell_iff`: the points of the
  realization lying over an open and over a closed cell.
* `TauCeti.RegularCellDecomposition.isTriangulable`: a Hausdorff space with a finite regular cell
  decomposition into finite-dimensional cells is triangulable.

## References

* A. Björner, *Posets, regular CW complexes and Bruhat order*, European J. Combin. 5 (1984), 7–16
  (a regular CW complex is homeomorphic to the order complex of its poset of closed cells).
-/

public section

noncomputable section

open Metric Set

universe u v w t

namespace TauCeti

namespace RegularCellDecomposition

variable {P : Type v} [PartialOrder P] {E : P → Type w} [∀ p, NormedAddCommGroup (E p)]
  [∀ p, NormedSpace ℝ (E p)] {X : Type u} [TopologicalSpace X] (D : RegularCellDecomposition P E X)

/-! ### Extended characteristic maps

The construction below scales vectors, so it uses the characteristic maps as functions on all of
`E p`, with an irrelevant value outside the closed unit ball. -/

open Classical in
/-- The characteristic map of `p`, extended by the centre of the cell outside the unit ball. -/
private def mapExt (p : P) (v : E p) : X :=
  if h : ‖v‖ ≤ 1 then D.map p ⟨v, mem_closedBall_zero_iff.2 h⟩ else D.center p

private theorem mapExt_of_norm_le {p : P} {v : E p} (hv : ‖v‖ ≤ 1) :
    D.mapExt p v = D.map p ⟨v, mem_closedBall_zero_iff.2 hv⟩ :=
  dite_eq_left hv

private theorem mapExt_zero (p : P) : D.mapExt p 0 = D.center p := by
  rw [D.mapExt_of_norm_le (by simp), center_def]

private theorem continuousOn_mapExt (p : P) : ContinuousOn (D.mapExt p) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (D.continuous_map p).congr fun v ↦
    (D.mapExt_of_norm_le (mem_closedBall_zero_iff.1 v.property)).symm

private theorem mapExt_mem_closedCell {p : P} {v : E p} (hv : ‖v‖ ≤ 1) :
    D.mapExt p v ∈ D.closedCell p :=
  D.mapExt_of_norm_le hv ▸ D.map_mem_closedCell _

private theorem mapExt_mem_openCell_iff {p : P} {v : E p} (hv : ‖v‖ ≤ 1) :
    D.mapExt p v ∈ D.openCell p ↔ ‖v‖ < 1 := by
  rw [D.mapExt_of_norm_le hv, map_mem_openCell_iff]

private theorem exists_lt_mapExt_mem_closedCell {p : P} {v : E p} (hv : ‖v‖ = 1) :
    ∃ q < p, D.mapExt p v ∈ D.closedCell q :=
  D.mapExt_of_norm_le hv.le ▸ D.exists_lt_map_mem_closedCell hv

private theorem mapExt_coord {p : P} {x : X} (h : x ∈ D.closedCell p) :
    D.mapExt p (D.coord p x) = x := by
  rw [D.mapExt_of_norm_le (D.norm_coord_le p x), D.map_coord h]

private theorem coord_mapExt {p : P} {v : E p} (hv : ‖v‖ ≤ 1) : D.coord p (D.mapExt p v) = v := by
  rw [D.mapExt_of_norm_le hv, coord_map]

/-! ### The point of a decreasing list of weighted cells -/

section
variable [Nonempty X]

/-- The point with weights `w` in the simplex of a decreasing list of cells: cone the point of the
tail from the centre of the first cell. Only the ratios of the weights matter. The value on the
empty list is never used. -/
private def flagPoint : List P → (P → ℝ) → X
  | [], _ => Classical.arbitrary X
  | p :: l, w =>
    D.mapExt p (((l.map w).sum / (w p + (l.map w).sum)) • D.coord p (flagPoint l w))

private theorem flagPoint_cons (p : P) (l : List P) (w : P → ℝ) : D.flagPoint (p :: l) w =
    D.mapExt p (((l.map w).sum / (w p + (l.map w).sum)) • D.coord p (D.flagPoint l w)) :=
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

private theorem flagPoint_cons_mem_closedCell (hw : 0 ≤ w) :
    D.flagPoint (p :: l) w ∈ D.closedCell p :=
  D.mapExt_mem_closedCell ((D.norm_smul_coord_le hw p l _).trans (ratio_mem hw p l).2)

/-- For nonnegative weights, a nonempty tail of a decreasing list gives a point of a cell smaller
than the first one. -/
private theorem exists_lt_flagPoint_mem_closedCell (hl : (p :: l).Pairwise (· > ·)) (hw : 0 ≤ w)
    (h : l ≠ []) : ∃ q < p, D.flagPoint l w ∈ D.closedCell q := by
  obtain ⟨q, l, rfl⟩ := List.exists_cons_of_ne_nil h
  exact ⟨q, (List.pairwise_cons.1 hl).1 q (by simp), D.flagPoint_cons_mem_closedCell hw⟩

omit [PartialOrder P] in
private theorem ne_nil_of_sum_pos (h : 0 < (l.map w).sum) : l ≠ [] := by
  rintro rfl
  simp at h

omit [PartialOrder P] in
private theorem sum_pos_of_ne_nil (hpos : ∀ q ∈ l, 0 < w q) (h : l ≠ []) : 0 < (l.map w).sum :=
  List.sum_pos _ (by simpa using hpos) (by simpa using h)

omit [PartialOrder P] in
/-- For positive weights, the ratio is positive exactly when the tail is nonempty. -/
private theorem ratio_pos_iff (hpos : ∀ q ∈ p :: l, 0 < w q) :
    0 < (l.map w).sum / (w p + (l.map w).sum) ↔ l ≠ [] := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro h rfl
    simp at h
  · have hs := sum_pos_of_ne_nil (fun q hq ↦ hpos q (List.mem_cons_of_mem _ hq)) h
    exact div_pos hs (add_pos (hpos p (by simp)) hs)

private theorem coord_flagPoint_cons (hw : 0 ≤ w) : D.coord p (D.flagPoint (p :: l) w) =
    ((l.map w).sum / (w p + (l.map w).sum)) • D.coord p (D.flagPoint l w) :=
  D.coord_mapExt ((D.norm_smul_coord_le hw p l _).trans (ratio_mem hw p l).2)

private theorem norm_coord_flagPoint_cons (hl : (p :: l).Pairwise (· > ·)) (hw : 0 ≤ w) :
    ‖D.coord p (D.flagPoint (p :: l) w)‖ = (l.map w).sum / (w p + (l.map w).sum) := by
  rw [D.coord_flagPoint_cons hw, norm_smul, Real.norm_of_nonneg (ratio_mem hw p l).1]
  obtain rfl | h := eq_or_ne l []
  · simp
  · obtain ⟨q, hq, hmem⟩ := D.exists_lt_flagPoint_mem_closedCell hl hw h
    rw [D.norm_coord_eq_one hq hmem, mul_one]

/-- If the weights are nonnegative and the first cell has positive weight, the point lies in its
open cell. -/
private theorem flagPoint_cons_mem_openCell (hw : 0 ≤ w) (hp : 0 < w p) :
    D.flagPoint (p :: l) w ∈ D.openCell p := by
  have h := sum_nonneg hw l
  refine (D.mapExt_mem_openCell_iff
    ((D.norm_smul_coord_le hw p l _).trans (ratio_mem hw p l).2)).2 ?_
  exact (D.norm_smul_coord_le hw p l _).trans_lt
    ((div_lt_one (add_pos_of_pos_of_nonneg hp h)).2 (lt_add_of_pos_left _ hp))

/-- Scaling the weights by a nonzero factor does not move the point. -/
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
/-- For nonnegative weights with positive sum on a decreasing list, cells of weight `0` can be left
out. -/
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
      obtain ⟨q, hq, hmem⟩ := D.exists_lt_flagPoint_mem_closedCell hl hw (ne_nil_of_sum_pos hs')
      rw [List.filter_cons_of_neg (by simpa using hp), ih hl' hs', flagPoint_cons, hp, zero_add,
        div_self hs'.ne', one_smul, D.mapExt_coord (D.closedCell_mono hq.le hmem)]
    · rw [List.filter_cons_of_pos (by simpa using hp), flagPoint_cons, flagPoint_cons, hsum]
      obtain h0 | h0 := (sum_nonneg hw l).eq_or_lt
      · simp [← h0]
      · rw [ih hl' h0]

/-- For proper model spaces and a Hausdorff space `X`, the point of a decreasing list depends
continuously on nonnegative weights, wherever their sum is positive. -/
private theorem continuousOn_flagPoint [∀ p, ProperSpace (E p)] [T2Space X]
    (hl : l.Pairwise (· > ·)) :
    ContinuousOn (D.flagPoint l) {w | 0 ≤ w ∧ 0 < (l.map w).sum} := by
  have hsum (l : List P) : Continuous fun w : P → ℝ ↦ (l.map w).sum :=
    continuous_list_sum l fun q _ ↦ continuous_apply q
  induction l with
  | nil => simp
  | cons p l ih =>
    have hl' := (List.pairwise_cons.1 hl).2
    refine (D.continuousOn_mapExt p).comp ?_ fun w hw ↦ mem_closedBall_zero_iff.2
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
      have hmaps : MapsTo (D.flagPoint l) {w | 0 ≤ w ∧ 0 < (l.map w).sum} (D.closedCell p) :=
        fun w hw ↦ by
          obtain ⟨q, hq, hmem⟩ :=
            D.exists_lt_flagPoint_mem_closedCell hl hw.1 (ne_nil_of_sum_pos hw.2)
          exact D.closedCell_mono hq.le hmem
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
      obtain ⟨q, hq, hmem⟩ := D.exists_lt_flagPoint_mem_closedCell hl hw hln
      obtain ⟨q', hq', hmem'⟩ := D.exists_lt_flagPoint_mem_closedCell hl' hw' hln'
      have hc := congrArg (D.coord p) h
      rw [D.coord_flagPoint_cons hw, D.coord_flagPoint_cons hw', hr] at hc
      have hc := smul_right_injective (E p) (div_pos hsp hS).ne' hc
      have htail : D.flagPoint l w = D.flagPoint l' w' := by
        rw [← D.mapExt_coord (D.closedCell_mono hq.le hmem), hc,
          D.mapExt_coord (D.closedCell_mono hq'.le hmem')]
      obtain ⟨rfl, hrat⟩ := ih (List.pairwise_cons.1 hl).2 (List.pairwise_cons.1 hl').2
        (fun q hq ↦ hpos q (by simp [hq])) (fun q hq ↦ hpos' q (by simp [hq])) hln hln' htail
      refine ⟨rfl, fun q hq ↦ ?_⟩
      obtain rfl | hq := List.mem_cons.1 hq
      · simpa using hhead
      · rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
          ← div_mul_div_cancel₀ hsp.ne', hrat q hq, ← hr, div_mul_div_cancel₀ hsp'.ne']

/-- For a well-founded order, every point of the closed cell `p` comes from a flag of cells below
`p`. -/
private theorem exists_flagPoint_eq [WellFoundedLT P] {x : X} (hx : x ∈ D.closedCell p) :
    ∃ (l : List P) (w : P → ℝ), l.Pairwise (· > ·) ∧ 0 ≤ w ∧ (∀ q, q ∈ l ↔ w q ≠ 0) ∧
      (l.map w).sum = 1 ∧ (∀ q ∈ l, q ≤ p) ∧ D.flagPoint l w = x := by
  classical
  induction p using WellFoundedLT.induction generalizing x with
  | ind p ih =>
  set v := D.coord p x with hv
  obtain h1 | h1 := (D.norm_coord_le p x).eq_or_lt
  · obtain ⟨q, hq, hxq⟩ := D.exists_lt_mapExt_mem_closedCell h1
    rw [D.mapExt_coord hx] at hxq
    obtain ⟨l, w, hl, hw, hm, hs, hle, hf⟩ := ih q hq hxq
    exact ⟨l, w, hl, hw, hm, hs, fun r hr ↦ (hle r hr).trans hq.le, hf⟩
  obtain h0 | h0 := eq_or_ne v 0
  · refine ⟨[p], Pi.single p 1, by simp, Pi.single_nonneg.2 zero_le_one, fun q ↦ ?_, by simp,
      by simp, ?_⟩
    · simp [Pi.single_apply]
    · rw [flagPoint_cons, List.map_nil, List.sum_nil, zero_div, zero_smul, ← h0, hv,
        D.mapExt_coord hx]
  · have hn : 0 < ‖v‖ := norm_pos_iff.2 h0
    have hu : ‖(‖v‖⁻¹ • v)‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    obtain ⟨q, hq, hyq⟩ := D.exists_lt_mapExt_mem_closedCell hu
    obtain ⟨l, w, hl, hw, hm, hs, hle, hf⟩ := ih q hq hyq
    have hlt : ∀ r ∈ l, r < p := fun r hr ↦ (hle r hr).trans_lt hq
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
    · rw [flagPoint_cons, D.flagPoint_congr hn.ne' hwl, hf, D.coord_mapExt hu.le, hsl, hpp,
        sub_add_cancel, div_one, smul_inv_smul₀ hn.ne', hv, D.mapExt_coord hx]

end

/-! ### The homeomorphism from the order complex -/

open _root_.AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

/-- The map from the realization of the order complex: a point goes to the point of its flag of
cells of positive weight. -/
private def realizationMap (x : Realization (orderComplex P)) : X :=
  have : Nonempty X := ⟨D.center (support_nonempty _ x).choose⟩
  D.flagPoint (Realization.exists_pairwise_gt_mem_iff_ne_zero x).choose x.val

/-- Unfolding `realizationMap` when `X` is already known to be nonempty. This holds by `rfl`:
the `Nonempty X` instance built in the body of `realizationMap` and the given one are proofs of the
same proposition, so they agree by proof irrelevance. -/
private theorem realizationMap_def [Nonempty X] (x : Realization (orderComplex P)) :
    D.realizationMap x =
      D.flagPoint (Realization.exists_pairwise_gt_mem_iff_ne_zero x).choose x.val :=
  rfl

/-- The map can be computed on any decreasing list containing the support of the point. -/
private theorem realizationMap_eq_flagPoint [Nonempty X] (x : Realization (orderComplex P))
    {l : List P} (hl : l.Pairwise (· > ·)) (h : ∀ p, x.val p ≠ 0 → p ∈ l) :
    D.realizationMap x = D.flagPoint l x.val := by
  classical
  rw [realizationMap_def, ← D.flagPoint_filter hl (Realization.nonneg _ x) (zero_lt_one.trans_eq
    (Realization.sum_map_eq_one_of_forall_mem _ x (hl.imp fun h ↦ h.ne') (by simpa using h)).symm)]
  have hc := (Realization.exists_pairwise_gt_mem_iff_ne_zero x).choose_spec
  refine congrArg (D.flagPoint · x.val) (hc.1.eq_of_mem_iff (hl.filter _) fun p ↦ ?_)
  rw [hc.2.2.1, List.mem_filter]
  simpa using h p

private theorem realizationMap_vertex (p : P) :
    D.realizationMap (vertex (orderComplex P) p) = D.center p := by
  classical
  have : Nonempty X := ⟨D.center p⟩
  rw [D.realizationMap_eq_flagPoint (l := [p]) _ (by simp) (by simp [Finsupp.single_apply])]
  simp [flagPoint_cons, D.mapExt_zero]

private theorem realizationMap_mem_openCell_iff {x : Realization (orderComplex P)} {p : P} :
    D.realizationMap x ∈ D.openCell p ↔ IsGreatest {q | x.val q ≠ 0} p := by
  have key {q : P} (hq : IsGreatest {q | x.val q ≠ 0} q) : D.realizationMap x ∈ D.openCell q := by
    have : Nonempty X := ⟨D.center q⟩
    obtain ⟨l, hl, hne, hmem, -⟩ := Realization.exists_pairwise_gt_mem_iff_ne_zero x
    rw [D.realizationMap_eq_flagPoint x hl fun p ↦ (hmem p).2]
    obtain ⟨r, l, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain rfl : r = q := by
      refine (hq.2 ((hmem r).1 (by simp))).antisymm ?_
      obtain rfl | h := List.mem_cons.1 ((hmem q).2 hq.1)
      · exact le_rfl
      · exact ((List.pairwise_cons.1 hl).1 q h).le
    exact D.flagPoint_cons_mem_openCell (Realization.nonneg _ x)
      ((Realization.nonneg _ x r).lt_of_ne' hq.1)
  refine ⟨fun h ↦ ?_, key⟩
  obtain ⟨q, hq⟩ := Realization.exists_isGreatest_ne_zero x
  exact D.eq_of_mem_openCell h (key hq) ▸ hq

private theorem realizationMap_mem_closedCell_iff [WellFoundedLT P]
    {x : Realization (orderComplex P)} {p : P} :
    D.realizationMap x ∈ D.closedCell p ↔ ∀ q, x.val q ≠ 0 → q ≤ p := by
  refine ⟨fun h q hq ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨r, hr, hx⟩ := D.exists_mem_openCell h
    exact (D.realizationMap_mem_openCell_iff.1 hx |>.2 hq).trans hr
  · obtain ⟨q, hq⟩ := Realization.exists_isGreatest_ne_zero x
    exact D.closedCell_mono (h q hq.1) (D.openCell_subset_closedCell q
      (D.realizationMap_mem_openCell_iff.2 hq))

private theorem continuous_realizationMap [∀ p, ProperSpace (E p)] [T2Space X] :
    Continuous D.realizationMap := by
  refine continuous_iff_faceInclusion.2 fun σ ↦ ?_
  have : Nonempty X := ⟨D.center (mem_orderComplex_iff.1 σ.property).1.choose⟩
  obtain ⟨l, hl, hmem⟩ := exists_pairwise_gt_of_mem_orderComplex σ.property
  have hsub (y : StandardSimplex σ.val) (p : P) (hp : (faceInclusion _ σ y).val p ≠ 0) : p ∈ l :=
    (hmem p).2 (StandardSimplex.support_subset y (by simpa using hp))
  have hcomp : D.realizationMap ∘ faceInclusion _ σ =
      D.flagPoint l ∘ fun y : StandardSimplex σ.val ↦ (y.val : P → ℝ) := by
    ext y
    simp [D.realizationMap_eq_flagPoint _ hl (hsub y)]
  rw [hcomp]
  refine (D.continuousOn_flagPoint hl).comp_continuous continuous_induced_dom fun y ↦ ?_
  rw [← faceInclusion_val (orderComplex P) σ y]
  exact ⟨Realization.nonneg _ _, zero_lt_one.trans_eq
    (Realization.sum_map_eq_one_of_forall_mem _ _ (hl.imp fun h ↦ h.ne')
      fun p hp ↦ hsub y p (Finsupp.mem_support_iff.1 hp)).symm⟩

private theorem injective_realizationMap : Function.Injective D.realizationMap := by
  intro x y h
  have : Nonempty X := ⟨D.realizationMap x⟩
  obtain ⟨l, hl, hne, hmem, hpos⟩ := Realization.exists_pairwise_gt_mem_iff_ne_zero x
  obtain ⟨l', hl', hne', hmem', hpos'⟩ := Realization.exists_pairwise_gt_mem_iff_ne_zero y
  rw [D.realizationMap_eq_flagPoint x hl fun p ↦ (hmem p).2,
    D.realizationMap_eq_flagPoint y hl' fun p ↦ (hmem' p).2] at h
  obtain ⟨rfl, hw⟩ := D.eq_of_flagPoint_eq hl hl' (Realization.nonneg _ x)
    (Realization.nonneg _ y) hpos hpos' hne hne' h
  rw [Realization.sum_map_eq_one_of_forall_mem _ x (hl.imp fun h ↦ h.ne') (by simp [hmem]),
    Realization.sum_map_eq_one_of_forall_mem _ y (hl'.imp fun h ↦ h.ne') (by simp [hmem'])] at hw
  refine Subtype.ext (Finsupp.ext fun p ↦ ?_)
  by_cases hp : p ∈ l
  · simpa using hw p hp
  · rw [not_not.1 (mt (hmem p).2 hp), not_not.1 (mt (hmem' p).2 hp)]

private theorem surjective_realizationMap [WellFoundedLT P] :
    Function.Surjective D.realizationMap := by
  classical
  intro x
  have : Nonempty X := ⟨x⟩
  obtain ⟨p, hp⟩ := D.exists_mem_closedCell x
  obtain ⟨l, w, hl, hw, hmem, hs, -, rfl⟩ := D.exists_flagPoint_eq hp
  let y : P →₀ ℝ := Finsupp.onFinset l.toFinset w fun q hq ↦ by simpa using (hmem q).2 hq
  have hsupp : y.support ⊆ l.toFinset := Finsupp.support_onFinset_subset
  have hne : l ≠ [] := by
    rintro rfl
    simp at hs
  have hy : y ∈ (standardGeometricComplex (orderComplex P)).space := by
    refine mem_realization_iff.2 ⟨l.toFinset, toFinset_mem_orderComplex hne (hl.imp le_of_lt), ?_⟩
    rw [Finset.coe_image]
    refine mem_standardSimplex_iff.2 ⟨hw, ?_, hsupp⟩
    rw [Finsupp.sum_of_support_subset _ hsupp _ (by simp),
      List.sum_toFinset _ (hl.imp fun h ↦ h.ne')]
    exact hs
  exact ⟨⟨y, hy⟩, D.realizationMap_eq_flagPoint ⟨y, hy⟩ hl fun q ↦ (hmem q).2⟩

/-- **A finite regular cell decomposition is triangulated by the order complex of its cells**: for a
finite decomposition of a Hausdorff space into unit balls of proper (that is, finite-dimensional)
normed spaces, the realization of the complex of chains of cells is homeomorphic to the space. On
the simplex of a chain it is the iterated cone from the centres of the cells of the chain. -/
def realizationHomeomorph [Finite P] [∀ p, ProperSpace (E p)] [T2Space X] :
    Realization (orderComplex P) ≃ₜ X :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨D.injective_realizationMap, D.surjective_realizationMap⟩)
    D.continuous_realizationMap

/-- The homeomorphism is the map built above; this unfolds `Continuous.homeoOfEquivCompactToT2` and
`Equiv.ofBijective`. -/
private theorem coe_realizationHomeomorph [Finite P] [∀ p, ProperSpace (E p)] [T2Space X] :
    ⇑D.realizationHomeomorph = D.realizationMap :=
  rfl

/-- The vertex `p` goes to the centre of the cell `p`. -/
@[simp]
theorem realizationHomeomorph_vertex [Finite P] [∀ p, ProperSpace (E p)] [T2Space X] (p : P) :
    D.realizationHomeomorph (vertex (orderComplex P) p) = D.center p := by
  rw [coe_realizationHomeomorph, realizationMap_vertex]

/-- A point of the realization lies over the open cell `p` exactly when `p` is the largest cell at
which it has a nonzero barycentric coordinate. -/
@[simp]
theorem realizationHomeomorph_mem_openCell_iff [Finite P] [∀ p, ProperSpace (E p)] [T2Space X]
    {x : Realization (orderComplex P)} {p : P} :
    D.realizationHomeomorph x ∈ D.openCell p ↔ IsGreatest {q | x.val q ≠ 0} p := by
  rw [coe_realizationHomeomorph, realizationMap_mem_openCell_iff]

/-- **The closed cell `p` is triangulated by the chains of cells below `p`.** A point of the
realization lies over the closed cell `p` exactly when its barycentric coordinates vanish outside
the cells `q ≤ p`. -/
@[simp]
theorem realizationHomeomorph_mem_closedCell_iff [Finite P] [∀ p, ProperSpace (E p)] [T2Space X]
    {x : Realization (orderComplex P)} {p : P} :
    D.realizationHomeomorph x ∈ D.closedCell p ↔ ∀ q, x.val q ≠ 0 → q ≤ p := by
  rw [coe_realizationHomeomorph, realizationMap_mem_closedCell_iff]

/-- **Unions of closed cells are full subcomplexes.** A point of the realization lies over the union
of the closed cells `p ∈ J` exactly when its barycentric coordinates vanish outside the cells that
are contained in one of them. -/
theorem realizationHomeomorph_mem_biUnion_closedCell_iff [Finite P] [∀ p, ProperSpace (E p)]
    [T2Space X] {x : Realization (orderComplex P)} {J : Set P} :
    D.realizationHomeomorph x ∈ ⋃ p ∈ J, D.closedCell p ↔
      ∀ q, x.val q ≠ 0 → ∃ p ∈ J, q ≤ p := by
  simp only [mem_iUnion₂, realizationHomeomorph_mem_closedCell_iff, exists_prop]
  refine ⟨fun ⟨p, hp, h⟩ q hq ↦ ⟨p, hp, h q hq⟩, fun h ↦ ?_⟩
  -- The largest cell of the chain that carries `x` lies in one of the given cells.
  obtain ⟨m, hm⟩ : ∃ m, D.realizationHomeomorph x ∈ D.openCell m :=
    let ⟨_, h⟩ := D.exists_mem_closedCell (D.realizationHomeomorph x)
    (D.exists_mem_openCell h).imp fun _ h ↦ h.2
  obtain ⟨hmx, hmax⟩ := D.realizationHomeomorph_mem_openCell_iff.1 hm
  obtain ⟨p, hp, hmp⟩ := h m hmx
  exact ⟨p, hp, fun q hq ↦ (hmax hq).trans hmp⟩

include D in
/-- **A Hausdorff space with a finite regular cell decomposition is triangulable**, when the cells
are unit balls of proper (that is, finite-dimensional) normed spaces. The vertices of the
triangulation may be taken in any universe. -/
theorem isTriangulable [Finite P] [∀ p, ProperSpace (E p)] [T2Space X] :
    IsTriangulable.{t} X := by
  have := D.compactSpace
  exact ((isTriangulable_iff X).2
    ⟨P, orderComplex P, ⟨D.realizationHomeomorph⟩⟩ : IsTriangulable.{v} X).lift_of_compactSpace

end RegularCellDecomposition

end TauCeti
