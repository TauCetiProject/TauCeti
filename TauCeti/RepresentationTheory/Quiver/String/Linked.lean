/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Relation
public import TauCeti.RepresentationTheory.Quiver.String.Overlap

/-!
# Edges of the overlap graph

The two cuts at the ends of a letter determine both the arrow and its direction.
Thus matched edges can be joined along a common middle edge. When the second
word is a string, a lift through a specified pair is unique.
-/

public section

namespace TauCeti.PathAlgebra.Position

open _root_.Quiver
open Relation (SymmGen)
open _root_.Quiver.Path (Position)
open _root_.Quiver.Path.Position

universe u v t

variable {Q : Type u} [Quiver.{v} Q] {a b c d : Symmetrify Q}
variable {w : Path a b} {w' : Path c d}

private theorem letter_eq {s t : Symmetrify Q} {e f : s ⟶ t} {x y : Position w}
    (h : Segment e.toPath x y) (g : Segment f.toPath x y) : e = f := by
  obtain ⟨l, _, _, -, rfl⟩ := segment_iff.mp h
  obtain ⟨l', _, _, -, he⟩ := segment_iff.mp g
  have he' : l.cons e = l'.cons f := by injection he
  exact eq_of_heq (Path.hom_heq_of_cons_eq_cons he')

private theorem opposite_segments {s t s' t' : Symmetrify Q}
    {e : s ⟶ t} {f : s' ⟶ t'} {x y : Position w}
    (h : Segment e.toPath x y) (g : Segment f.toPath y x) : False := by
  have h₁ := h.left_length_eq
  have h₂ := g.left_length_eq
  rw [Path.length_toPath] at h₁ h₂
  omega

private theorem step_label_eq {i j : Q} {e f : i ⟶ j} {x y : Position w}
    (h : Step e x y) (g : Step f x y) : e = f := by
  rcases step_iff.mp h with h | h <;> rcases step_iff.mp g with g | g
  · exact Sum.inl.inj (letter_eq h g)
  · exact (opposite_segments h g).elim
  · exact (opposite_segments h g).elim
  · exact Sum.inr.inj (letter_eq h g)

private theorem step_asymm {i j m n : Q} {e : i ⟶ j} {f : m ⟶ n} {x y : Position w}
    (h : Step e x y) (g : Step f y x) : False := by
  obtain rfl : i = n := h.source.symm.trans g.target
  obtain rfl : j = m := h.target.symm.trans g.source
  rcases step_iff.mp h with h | h <;> rcases step_iff.mp g with g | g
  · exact opposite_segments h g
  · cases letter_eq h g
  · cases letter_eq h g
  · exact opposite_segments h g

/-- Two links with the same middle edge induce a link on the outer words. -/
theorem linked_join {x x' : Position w} {y y' : Position w'} {a₁ b₁ : Symmetrify Q}
    {w₁ : Path a₁ b₁} {z z' : Position w₁}
    (h : SymmGen MatchingStep (x, y) (x', y'))
    (g : SymmGen MatchingStep (y, z) (y', z')) :
    SymmGen MatchingStep (x, z) (x', z') := by
  rcases h with h | h <;> rcases g with g | g <;>
    obtain ⟨i, j, e, hx, hy⟩ := matchingStep_iff.mp h <;>
    obtain ⟨m, n, f, ht, hz⟩ := matchingStep_iff.mp g
  · obtain rfl : i = m := hy.source.symm.trans ht.source
    obtain rfl : j = n := hy.target.symm.trans ht.target
    obtain rfl := step_label_eq hy ht
    exact Or.inl (matchingStep_iff.mpr ⟨_, _, _, hx, hz⟩)
  · exact (step_asymm hy ht).elim
  · exact (step_asymm hy ht).elim
  · obtain rfl : i = m := hy.source.symm.trans ht.source
    obtain rfl : j = n := hy.target.symm.trans ht.target
    obtain rfl := step_label_eq hy ht
    exact Or.inr (matchingStep_iff.mpr ⟨_, _, _, hx, hz⟩)

/-- A fixed first edge lifts at most once from a given position of a string. -/
theorem linked_unique {k : Type t} [Semiring k] [Finite Q] {I : Ideal (pathAlgebra k Q)}
    (hw' : IsString I w') {x x' : Position w} {y y' z : Position w'}
    (h : SymmGen MatchingStep (x, y) (x', y'))
    (g : SymmGen MatchingStep (x, y) (x', z)) : y' = z := by
  rcases h with h | h <;> rcases g with g | g <;>
    obtain ⟨i, j, e, hx, hy⟩ := matchingStep_iff.mp h <;>
    obtain ⟨m, n, f, ht, hz⟩ := matchingStep_iff.mp g
  · obtain rfl : i = m := hx.source.symm.trans ht.source
    obtain rfl : j = n := hx.target.symm.trans ht.target
    obtain rfl := step_label_eq hx ht
    exact hw'.hasUniqueSteps.eq hy hz
  · exact (step_asymm hx ht).elim
  · exact (step_asymm hx ht).elim
  · obtain rfl : i = m := hx.source.symm.trans ht.source
    obtain rfl : j = n := hx.target.symm.trans ht.target
    obtain rfl := step_label_eq hx ht
    exact hw'.step_eq_of_target_eq hy hz

private theorem diagonal_start {i : Symmetrify Q} (l : Path a i) (r : Path i b)
    (h : l.comp r = w) :
    let x : Position w := ⟨i, l, r, h⟩
    let o : Position w := ⟨a, Path.nil, w, Path.nil_comp w⟩
    Quot.mk MatchingStep (x, x) = Quot.mk MatchingStep (o, o) := by
  revert r
  induction l with
  | nil =>
    intro r h
    have he : (⟨a, Path.nil, r, h⟩ : Position w) = ⟨a, Path.nil, w, Path.nil_comp w⟩ :=
      ext_length rfl
    dsimp only
    rw [he]
  | cons l f ih =>
    intro r h
    have h' : l.comp (f.toPath.comp r) = w := (Path.comp_assoc l f.toPath r).symm.trans h
    refine Eq.trans ?_ (ih _ h')
    cases f with
    | inl e =>
      have he := Step.positive (e := e) l r h
      apply Eq.symm
      apply Quot.sound
      exact matchingStep_iff.mpr ⟨_, _, _, he, he⟩
    | inr e =>
      have he := Step.negative (e := e) l r h
      apply Quot.sound
      exact matchingStep_iff.mpr ⟨_, _, _, he, he⟩

/-- All diagonal pairs belong to a single component, including on an empty word. -/
theorem diagonal_eq (x y : Position w) :
    Quot.mk MatchingStep (x, x) = Quot.mk MatchingStep (y, y) :=
  (diagonal_start x.left x.right x.eq_comp).trans
    (diagonal_start y.left y.right y.eq_comp).symm

end TauCeti.PathAlgebra.Position
