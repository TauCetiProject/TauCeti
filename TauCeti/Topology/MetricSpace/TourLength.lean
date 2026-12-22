/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Rotate
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Lengths of closed tours

The tour length of a list `l` of points is the length of the closed route that visits the
entries of `l` in order and returns from the last entry to the first. The main result is the
shortcutting bound: a sublist of `l` is a tour that is not longer than `l` in a pseudometric
space, because by the triangle inequality the omission of an entry replaces two consecutive
steps by one step that is not longer.

## Main definitions

* `List.tourLength l`: the sum `(List.zipWith dist l (l.rotate 1)).sum` of the distances from
  each entry of `l` to the next one and from the last entry to the first.

## Main statements

* `List.tourLength_def`: the defining formula.
* `List.tourLength_nil`, `List.tourLength_singleton`, `List.tourLength_pair`: a list with at
  most one entry has length `0`, and `[a, b]` has length `2 * dist a b`.
* `List.tourLength_cons`: the length of `a :: l` as a sum along the route from `a` back to `a`.
* `List.tourLength_rotate`, `List.IsRotated.tourLength_eq`, `List.tourLength_reverse`: the length
  does not change under rotation and reversal of the list.
* `List.Sublist.sum_zipWith_dist_le`: the omission of interior points does not make a route
  from `s` to `e` longer.
* `List.tourLength_le_of_sublist`: a sublist of `l` has tour length at most that of `l`.
* `List.tourLength_nonneg`: the tour length is nonnegative.

## References

* David P. Williamson and David B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
  University Press, 2011 (electronic web edition), Section 2.4, the argument before Theorem 2.12,
  pp. 45-46.
-/

public section

namespace List

variable {V : Type*}

section Dist

variable [Dist V]

/-- The length of the closed route through the entries of `l` in order: the sum of the distances
from each entry to the next one and from the last entry to the first. -/
noncomputable def tourLength (l : List V) : ℝ :=
  (zipWith dist l (l.rotate 1)).sum

/-- The defining formula of `tourLength`. -/
theorem tourLength_def (l : List V) : l.tourLength = (zipWith dist l (l.rotate 1)).sum := (rfl)

/-- The empty list has tour length `0`. -/
@[simp]
theorem tourLength_nil : ([] : List V).tourLength = 0 := by
  simp [tourLength_def]

/-- The length of `a :: l` is the sum of the distances along the route `a :: (l ++ [a])`. -/
theorem tourLength_cons (a : V) (l : List V) :
    (a :: l).tourLength = ((a :: l).zipWith dist (l ++ [a])).sum := by
  rw [tourLength_def, rotate_cons_succ, rotate_zero]

/-- The tour length does not change under rotation of the list. -/
@[simp]
theorem tourLength_rotate (l : List V) (n : ℕ) : (l.rotate n).tourLength = l.tourLength := by
  rw [tourLength_def, tourLength_def, rotate_rotate, add_comm, ← rotate_rotate,
    ← zipWith_rotate_distrib _ _ _ _ (length_rotate l 1).symm, sum_rotate]

/-- Two lists that are rotations of each other have the same tour length. -/
theorem IsRotated.tourLength_eq {l l' : List V} (h : l ~r l') :
    l.tourLength = l'.tourLength := by
  obtain ⟨n, rfl⟩ := h
  exact (tourLength_rotate l n).symm

end Dist

section PseudoMetricSpace

variable [PseudoMetricSpace V]

/-- A list with one entry has tour length `0`. -/
@[simp]
theorem tourLength_singleton (a : V) : [a].tourLength = 0 := by
  simp [tourLength_cons]

/-- The tour through two points goes from `a` to `b` and back. -/
@[simp]
theorem tourLength_pair (a b : V) : [a, b].tourLength = 2 * dist a b := by
  simp [tourLength_cons, dist_comm b a, two_mul]

/-- The tour length does not change under reversal of the list. -/
@[simp]
theorem tourLength_reverse (l : List V) : l.reverse.tourLength = l.tourLength := by
  cases l with
  | nil => simp
  | cons a t =>
    have hlen : (a :: t).length = (t ++ [a]).length := by simp
    rw [reverse_cons, (isRotated_append (l := t.reverse) (l' := [a])).tourLength_eq,
      singleton_append, tourLength_cons, tourLength_cons]
    conv_rhs => rw [← sum_reverse, reverse_zipWith hlen, zipWith_comm_of_comm dist_comm]
    simp

/-- Omitting interior points does not make a route from `s` to `e` longer: if `m'` is a sublist
of `m`, the route `s :: (m' ++ [e])` is not longer than the route `s :: (m ++ [e])`. -/
theorem Sublist.sum_zipWith_dist_le {m' m : List V} (h : m' <+ m) (s e : V) :
    ((s :: m').zipWith dist (m' ++ [e])).sum ≤ ((s :: m).zipWith dist (m ++ [e])).sum := by
  induction h generalizing s with
  | slnil => exact le_rfl
  | @cons m' m a _ ih =>
    refine (ih s).trans ?_
    cases m with
    | nil => simpa using dist_triangle s a e
    | cons c r =>
      simp only [cons_append, zipWith_cons_cons, sum_cons]
      linarith [dist_triangle s a c]
  | @cons_cons m' m a _ ih =>
    simp only [cons_append, zipWith_cons_cons, sum_cons]
    gcongr
    exact ih a

/-- **Shortcutting.** A sublist of `l` has tour length at most that of `l`. -/
theorem tourLength_le_of_sublist {l l' : List V} (h : l' <+ l) :
    l'.tourLength ≤ l.tourLength := by
  induction h with
  | slnil => exact le_rfl
  | @cons l' l a _ ih =>
    refine ih.trans ?_
    cases l with
    | nil => simp
    | cons c r =>
      rw [← tourLength_rotate (a :: c :: r) 1, rotate_cons_succ, rotate_zero, cons_append,
        tourLength_cons, tourLength_cons]
      exact (sublist_append_left r [a]).sum_zipWith_dist_le c c
  | @cons_cons l' l a h _ =>
    rw [tourLength_cons, tourLength_cons]
    exact h.sum_zipWith_dist_le a a

/-- The tour length is nonnegative. -/
theorem tourLength_nonneg (l : List V) : 0 ≤ l.tourLength := by
  simpa using tourLength_le_of_sublist (nil_sublist l)

end PseudoMetricSpace

end List
