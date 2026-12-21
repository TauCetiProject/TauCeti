/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Quiver.Symmetric
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Combinatorics.Quiver.Path.Vertices

/-!
# Positions of a string

A position is a cut of the word into a prefix and a suffix. This keeps both paths
available for testing incident letters and distinguishes repeated visits to a vertex.
The prefix length enumerates the positions starting from zero.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver

universe u v

variable {Q : Type u} [Quiver.{v} Q] {a b : Symmetrify Q}

/-- A position in the doubled quiver word, including its initial and final cuts. -/
structure Position (w : Path a b) where
  /-- The vertex visited at this position. -/
  vertex : Symmetrify Q
  /-- The part traversed before this visit. -/
  left : Path a vertex
  /-- The part still to be traversed. -/
  right : Path vertex b
  /-- The two parts recover the entire word. -/
  eq_comp : left.comp right = w

namespace Position

variable {w : Path a b}

/-- Prefix and suffix lengths add to the length of the word. -/
theorem length_add (x : Position w) : x.left.length + x.right.length = w.length :=
  (Path.length_comp x.left x.right).symm.trans (congrArg Path.length x.eq_comp)

private theorem vertex_eq_get (x : Position w) (h : x.left.length < w.vertices.length) :
    x.vertex = w.vertices.get ⟨x.left.length, h⟩ := by
  obtain ⟨v, l, r, rfl⟩ := x
  exact (Path.vertices_comp_get_length_eq l r).symm

/-- A position is uniquely specified by the length of its prefix. -/
theorem ext_length {x y : Position w} (h : x.left.length = y.left.length) : x = y := by
  have hx : x.left.length < w.vertices.length := by
    rw [Path.vertices_length, ← x.length_add]
    omega
  have hv : x.vertex = y.vertex := by
    rw [x.vertex_eq_get hx, y.vertex_eq_get (h ▸ hx)]
    congr 1
    exact Fin.ext h
  obtain ⟨i, l, r, e⟩ := x
  obtain ⟨j, l', r', e'⟩ := y
  dsimp only at hv
  subst j
  obtain ⟨rfl, rfl⟩ := (Path.comp_inj' h).mp (e.trans e'.symm)
  rfl

/-- Number the cuts of the word in traversal order. -/
noncomputable def indexEquiv (w : Path a b) : Position w ≃ Fin (w.length + 1) :=
  Equiv.ofBijective
    (fun x : Position w => ⟨x.left.length, by have := x.length_add; omega⟩) <| by
    constructor
    · exact fun _ _ h => ext_length (congrArg Fin.val h)
    · intro i
      obtain ⟨v, l, r, e, hl⟩ := w.exists_eq_comp_of_le_length (Nat.le_of_lt_succ i.isLt)
      exact ⟨⟨v, l, r, e.symm⟩, Fin.ext hl⟩

@[simp]
theorem indexEquiv_val (x : Position w) : (indexEquiv w x).val = x.left.length := (rfl)

instance : Finite (Position w) := Finite.of_equiv _ (indexEquiv w).symm

/-- The basis of a string module has one more position than the number of letters. -/
@[simp]
theorem card (w : Path a b) : Nat.card (Position w) = w.length + 1 :=
  (Nat.card_congr (indexEquiv w)).trans (Nat.card_fin _)

/-- Reverse traversal exchanges the two parts of a cut and reverses each part. -/
@[expose] def rev (x : Position w) : Position w.reverse where
  vertex := x.vertex
  left := x.right.reverse
  right := x.left.reverse
  eq_comp := by rw [← Path.reverse_comp, x.eq_comp]

@[simp]
theorem rev_vertex (x : Position w) : x.rev.vertex = x.vertex := (rfl)

@[simp]
theorem rev_left (x : Position w) : x.rev.left = x.right.reverse := (rfl)

@[simp]
theorem rev_right (x : Position w) : x.rev.right = x.left.reverse := (rfl)

/-- Reversal bijects the positions of a word with those of its formal inverse. -/
def revEquiv (w : Path a b) : Position w ≃ Position w.reverse where
  toFun := rev
  invFun x := ⟨x.vertex, x.right.reverse, x.left.reverse, by
    rw [← Path.reverse_comp, x.eq_comp, Path.reverse_reverse]⟩
  left_inv x := by
    apply ext_length
    -- Evaluate the prefix of the cut constructed by the inverse function.
    change x.left.reverse.reverse.length = _
    rw [Path.reverse_reverse]
  right_inv x := by
    apply ext_length
    -- Evaluate the prefix of the cut constructed by the inverse function.
    change x.left.reverse.reverse.length = _
    rw [Path.reverse_reverse]

@[simp]
theorem revEquiv_apply (x : Position w) : revEquiv w x = x.rev := (rfl)

end Position

end TauCeti.PathAlgebra
