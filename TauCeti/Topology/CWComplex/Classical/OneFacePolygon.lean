/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# Characteristic maps for a polygon quotient with one face

Vertex positions, edge partial equivalences and a face partial equivalence determine the maps of
the cells in dimensions zero, one and two. The indexing family is empty in higher dimensions.

* `TauCeti.OneFacePolygon.Cell` is the dimension-indexed family of cells.
* `TauCeti.OneFacePolygon.cellMap` gives the characteristic maps of those cells.
* `TauCeti.OneFacePolygon.pairwiseDisjoint_cellMap` provides open-cell disjointness for the
  CW constructor from the disjointness of the vertex, edge and face images.
-/

public section

open Metric Set

universe u v

namespace TauCeti.OneFacePolygon

/-- The vertices, edges and single face, grouped by dimension. -/
abbrev Cell (V E : Type u) : ℕ → Type u
  | 0 => V
  | 1 => E
  | 2 => PUnit
  | _ + 3 => PEmpty

/-- A polygon with finitely many vertices and edges has finitely many cells in every dimension. -/
theorem finite_cell (V E : Type u) [Finite V] [Finite E] : ∀ n, Finite (Cell V E n)
  | 0 => inferInstanceAs (Finite V)
  | 1 => inferInstanceAs (Finite E)
  | 2 => inferInstanceAs (Finite PUnit)
  | _ + 3 => inferInstanceAs (Finite PEmpty)

/-- A polygon has no cells of dimension three or higher. -/
theorem isEmpty_cell_of_three_le {V E : Type u} {n : ℕ} (hn : 3 ≤ n) : IsEmpty (Cell V E n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact inferInstanceAs (IsEmpty PEmpty)

variable {V E : Type u} {X : Type v} (vertex : V → X)
  (edge : E → PartialEquiv (Fin 1 → ℝ) X) (face : PartialEquiv (Fin 2 → ℝ) X)

/-- The characteristic map on a vertex is the constant partial equivalence at its position.
The characteristic maps on edges and the face are the given partial equivalences. -/
def cellMap : (n : ℕ) → Cell V E n → PartialEquiv (Fin n → ℝ) X
  | 0, i => PartialEquiv.single 0 (vertex i)
  | 1, i => edge i
  | 2, _ => face
  | _ + 3, i => i.elim

@[simp]
theorem cellMap_zero (i : V) : cellMap vertex edge face 0 i = PartialEquiv.single 0 (vertex i) := by
  simp [cellMap]

@[simp]
theorem cellMap_one (i : E) : cellMap vertex edge face 1 i = edge i := by
  simp [cellMap]

@[simp]
theorem cellMap_two (i : PUnit) : cellMap vertex edge face 2 i = face := by
  simp [cellMap]

/-- The image of a nonempty subset of the model zero-cell is the singleton at that vertex. -/
theorem image_cellMap_zero (i : V) {s : Set (Fin 0 → ℝ)} (hs : s.Nonempty) :
    cellMap vertex edge face 0 i '' s = {vertex i} :=
  hs.image_const _

/-- If the edge and face maps have open unit ball sources, so does every characteristic map. -/
theorem cellMap_source (hedge : ∀ i, (edge i).source = ball 0 1) (hface : face.source = ball 0 1) :
    ∀ (n : ℕ) (i : Cell V E n), (cellMap vertex edge face n i).source = ball 0 1
  | 0, _ => by
    rw [cellMap_zero, PartialEquiv.single_source, ball_eq_singleton_of_subsingleton one_pos]
  | 1, i => hedge i
  | 2, _ => hface
  | _ + 3, i => i.elim

/-- The open-cell images are pairwise disjoint if the vertices are distinct, each vertex misses
every open edge and the open face, and the open edges are pairwise disjoint and miss the face. -/
theorem pairwiseDisjoint_cellMap (hvertex : Function.Injective vertex)
    (hvertex_edge : ∀ i j, vertex i ∉ edge j '' ball 0 1)
    (hvertex_face : ∀ i, vertex i ∉ face '' ball 0 1)
    (hedge : Pairwise fun i j ↦ Disjoint (edge i '' ball 0 1) (edge j '' ball 0 1))
    (hedge_face : ∀ i, Disjoint (edge i '' ball 0 1) (face '' ball 0 1)) :
    (univ : Set (Σ n, Cell V E n)).PairwiseDisjoint
      (fun ni ↦ cellMap vertex edge face ni.1 ni.2 '' ball 0 1) := by
  have hzero (i : V) : cellMap vertex edge face 0 i '' ball 0 1 = {vertex i} :=
    image_cellMap_zero vertex edge face i (nonempty_ball.2 one_pos)
  rw [PairwiseDisjoint, pairwise_univ]
  rintro ⟨n, i⟩ ⟨m, j⟩ hij
  match n, i, m, j with
  | 0, i, 0, j =>
    rw [Function.onFun, hzero, hzero, disjoint_singleton]
    exact hvertex.ne fun h ↦ hij (congrArg (Sigma.mk 0) h)
  | 0, i, 1, j =>
    simpa only [Function.onFun, hzero, cellMap_one, disjoint_singleton_left] using hvertex_edge i j
  | 1, i, 0, j =>
    simpa only [Function.onFun, hzero, cellMap_one, disjoint_singleton_right] using hvertex_edge j i
  | 0, i, 2, j =>
    simpa only [Function.onFun, hzero, cellMap_two, disjoint_singleton_left] using hvertex_face i
  | 2, i, 0, j =>
    simpa only [Function.onFun, hzero, cellMap_two, disjoint_singleton_right] using hvertex_face j
  | 1, i, 1, j =>
    exact hedge fun h ↦ hij (congrArg (Sigma.mk 1) h)
  | 1, i, 2, _ => exact hedge_face i
  | 2, _, 1, j => exact (hedge_face j).symm
  | 2, ⟨⟩, 2, ⟨⟩ => exact (hij rfl).elim
  | _ + 3, i, _, _ | _, _, _ + 3, i => exact i.elim

end TauCeti.OneFacePolygon
