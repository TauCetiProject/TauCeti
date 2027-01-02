/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coxeter.Matrix
public import TauCeti.RepresentationTheory.Species.LabeledGraph
import TauCeti.RepresentationTheory.Species.ShortSequences

/-!
# Orienting a Coxeter diagram by dimension sequences

On a pair of vertices joined by an edge, its exponent is the length of the
dimension sequence in the chosen direction. The sequence in the opposite direction
is trivial. Reversing incident edges and rotating their labels preserves this data.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite representation
type*, LNM 832 (1980), §3, pp. 236–237.
-/

public section

namespace TauCeti.DimensionSequence.LabeledGraph

variable {V : Type*} {G : LabeledGraph V} {C : CoxeterMatrix V}

/-- An orientation of a Coxeter diagram by dimension sequences. An exponent of two
gives two trivial labels. An infinite exponent (encoded as zero) admits no such labeling. -/
structure IsOrientation (G : LabeledGraph V) (C : CoxeterMatrix V) : Prop where
  /-- Loops are excluded. -/
  loopless (i : V) : G.label i i = [0, 0]
  /-- One direction carries the prescribed length and the other is trivial. -/
  edge (i j : V) (hne : i ≠ j) :
    (G.label i j).length = C i j ∧ G.label j i = [0, 0] ∨
    G.label i j = [0, 0] ∧ (G.label j i).length = C i j

namespace IsOrientation

/-- Two distinct vertices are nonadjacent precisely when both labels are trivial. -/
theorem eq_two_iff (h : G.IsOrientation C) {i j : V} (hne : i ≠ j) :
    C i j = 2 ↔ G.label i j = [0, 0] ∧ G.label j i = [0, 0] := by
  rcases h.edge i j hne with ⟨hl, he⟩ | ⟨he, hl⟩
  · rw [← hl, he, eq_self, and_true]
    exact ⟨(G.isDimensionSequence i j).eq_of_length_eq_two, fun e => by simp [e]⟩
  · rw [← hl, he, eq_self, true_and]
    exact ⟨(G.isDimensionSequence j i).eq_of_length_eq_two, fun e => by simp [e]⟩

/-- An edge of exponent three carries `[1, 1, 1]` in the direction selected by the flag.
A true flag selects the direction from `i` to `j`. -/
theorem exists_labels_of_eq_three (h : G.IsOrientation C) {i j : V} (hlen : C i j = 3) :
    ∃ a : Bool, G.label i j = (if a then [1, 1, 1] else [0, 0]) ∧
      G.label j i = (if a then [0, 0] else [1, 1, 1]) := by
  have hij : i ≠ j := by
    intro he
    subst j
    exact (by decide : (1 : ℕ) ≠ 3) ((C.diagonal i).symm.trans hlen)
  rcases h.edge i j hij with ⟨hl, he⟩ | ⟨he, hl⟩
  · exact ⟨true, (G.isDimensionSequence i j).eq_of_length_eq_three (hl.trans hlen), he⟩
  · exact ⟨false, he, (G.isDimensionSequence j i).eq_of_length_eq_three (hl.trans hlen)⟩

/-- An edge of exponent five carries a rotation of the Schofield sequence.
A true flag selects the direction from `i` to `j`. -/
theorem exists_labels_of_eq_five (h : G.IsOrientation C) {i j : V} (hlen : C i j = 5) :
    ∃ (a : Bool) (k : Fin 5),
      G.label i j = (if a then [1, 2, 2, 1, 3].rotate k.val else [0, 0]) ∧
      G.label j i = (if a then [0, 0] else [1, 2, 2, 1, 3].rotate k.val) := by
  have hij : i ≠ j := by
    intro he
    subst j
    exact (by decide : (1 : ℕ) ≠ 5) ((C.diagonal i).symm.trans hlen)
  rcases h.edge i j hij with ⟨hl, he⟩ | ⟨he, hl⟩
  · obtain ⟨k, hk⟩ :=
      (G.isDimensionSequence i j).exists_rotate_of_length_eq_five (hl.trans hlen)
    exact ⟨true, k, hk, he⟩
  · obtain ⟨k, hk⟩ :=
      (G.isDimensionSequence j i).exists_rotate_of_length_eq_five (hl.trans hlen)
    exact ⟨false, k, he, hk⟩

/-- Reversing incident arrows and rotating their labels preserves the Coxeter diagram. -/
theorem reflectAt [DecidableEq V] (h : G.IsOrientation C) (i : V) :
    (G.reflectAt i).IsOrientation C where
  loopless j := by
    by_cases hj : j = i
    · subst j
      simp [h.loopless]
    · simp [hj, h.loopless]
  edge j k hjk := by
    have rot (l : List ℕ) : l.rotate 1 = [0, 0] ↔ l = [0, 0] := List.rotate_eq_iff
    by_cases hinc : j = i ∨ k = i
    · simpa only [LabeledGraph.reflectAt, ite_eq_left hinc, ite_eq_left hinc.symm,
        List.length_rotate, rot, or_comm, and_comm] using h.edge j k hjk
    · obtain ⟨hj, hk⟩ := not_or.mp hinc
      simpa only [label_reflectAt_of_ne_of_ne _ hj hk, label_reflectAt_of_ne_of_ne _ hk hj]
        using h.edge j k hjk

/-- Reversing all arrows and reading each label backwards preserves the Coxeter diagram. -/
theorem op (h : G.IsOrientation C) : G.op.IsOrientation C where
  loopless i := by simp [h.loopless]
  edge i j hij := by
    have rev (l : List ℕ) : l.reverse = [0, 0] ↔ l = [0, 0] := List.reverse_eq_iff
    simpa only [label_op, List.length_reverse, rev, or_comm, and_comm] using h.edge i j hij

/-- Reflecting at any list of vertices preserves the underlying Coxeter diagram. -/
theorem reflectList [DecidableEq V] (h : G.IsOrientation C) (l : List V) :
    (G.reflectList l).IsOrientation C := by
  induction l generalizing G with
  | nil => exact h
  | cons i _ ih => exact ih (h.reflectAt i)

/-- Source reflection preserves the underlying Coxeter diagram. -/
theorem unreflectAt [DecidableEq V] (h : G.IsOrientation C) (i : V) :
    (G.unreflectAt i).IsOrientation C := by
  rw [unreflectAt_def]
  exact (h.op.reflectAt i).op

end IsOrientation

/-- Reversal leaves the underlying diagram unchanged. -/
@[simp] theorem isOrientation_op_iff : G.op.IsOrientation C ↔ G.IsOrientation C :=
  ⟨fun h => by simpa only [op_op] using h.op, IsOrientation.op⟩

variable [DecidableEq V]

/-- Reflection at a vertex leaves the underlying diagram unchanged. -/
@[simp] theorem isOrientation_reflectAt_iff (i : V) :
    (G.reflectAt i).IsOrientation C ↔ G.IsOrientation C :=
  ⟨fun h => by simpa only [unreflectAt_reflectAt] using h.unreflectAt i,
    fun h => h.reflectAt i⟩

/-- The inverse reflection leaves the underlying diagram unchanged. -/
@[simp] theorem isOrientation_unreflectAt_iff (i : V) :
    (G.unreflectAt i).IsOrientation C ↔ G.IsOrientation C := by
  rw [unreflectAt_def, isOrientation_op_iff, isOrientation_reflectAt_iff, isOrientation_op_iff]

/-- The orientation condition is invariant under any list of reflections. -/
@[simp] theorem isOrientation_reflectList_iff (l : List V) :
    (G.reflectList l).IsOrientation C ↔ G.IsOrientation C := by
  refine ⟨fun h => ?_, fun h => h.reflectList l⟩
  simpa only [reflectList_reverse_op_reflectList, op_op] using (h.op.reflectList l.reverse).op

end TauCeti.DimensionSequence.LabeledGraph
