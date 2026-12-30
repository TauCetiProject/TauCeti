/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.String.Overlap

/-!
# Edges of the overlap graph

The two cuts at the ends of a letter determine both the arrow and its direction.
Thus matched edges can be joined along a common middle edge. When the second
word is reduced, a lift through a specified pair is unique.
-/

public section

namespace TauCeti.PathAlgebra.Position

open _root_.Quiver
open Relation (SymmGen)
open _root_.Quiver.Path (Position)
open _root_.Quiver.Path.Position

universe u v

variable {Q : Type u} [Quiver.{v} Q] {a b c d : Symmetrify Q}
variable {w : Path a b} {w' : Path c d}

/-- Two links with the same middle edge induce a link on the outer words. -/
theorem symmGen_matchingStep_comp {x x' : Position w} {y y' : Position w'} {a₁ b₁ : Symmetrify Q}
    {w₁ : Path a₁ b₁} {z z' : Position w₁}
    (h : SymmGen MatchingStep (x, y) (x', y'))
    (g : SymmGen MatchingStep (y, z) (y', z')) :
    SymmGen MatchingStep (x, z) (x', z') := by
  rcases h with h | h <;> rcases g with g | g <;>
    obtain ⟨i, j, e, hx, hy⟩ := matchingStep_iff.mp h <;>
    obtain ⟨m, n, f, ht, hz⟩ := matchingStep_iff.mp g
  case inl.inr | inr.inl => exact (hy.asymm ht).elim
  all_goals
    obtain rfl : i = m := hy.source.symm.trans ht.source
    obtain rfl : j = n := hy.target.symm.trans ht.target
    obtain rfl := hy.label_eq ht
  · exact Or.inl (matchingStep_iff.mpr ⟨_, _, _, hx, hz⟩)
  · exact Or.inr (matchingStep_iff.mpr ⟨_, _, _, hx, hz⟩)

/-- A fixed first edge lifts at most once from a given cut of a reduced word. -/
theorem symmGen_matchingStep_right_unique (hw' : w'.IsReduced)
    {x x' : Position w} {y y' z : Position w'}
    (h : SymmGen MatchingStep (x, y) (x', y'))
    (g : SymmGen MatchingStep (x, y) (x', z)) : y' = z := by
  rcases symmGen_matchingStep_comp (symmGen_matchingStep_swap h) g with he | he <;>
    obtain ⟨_, _, _, hy, hz⟩ := matchingStep_iff.mp he
  · exact hw'.hasUniqueSteps.eq hy hz
  · exact hw'.step_eq_of_target_eq hy hz

private theorem diagonal_start {i : Symmetrify Q} (l : Path a i) (r : Path i b)
    (h : l.comp r = w) :
    let x : Position w := ⟨i, l, r, h⟩
    let o : Position w := ⟨a, Path.nil, w, Path.nil_comp w⟩
    Quot.mk MatchingStep (x, x) = Quot.mk MatchingStep (o, o) := by
  induction l with
  | nil =>
    have he : (⟨a, Path.nil, r, h⟩ : Position w) = ⟨a, Path.nil, w, Path.nil_comp w⟩ :=
      ext_length rfl
    dsimp only
    rw [he]
  | cons l f ih =>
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
theorem quot_mk_self_eq_quot_mk_self (x y : Position w) :
    Quot.mk MatchingStep (x, x) = Quot.mk MatchingStep (y, y) :=
  (diagonal_start x.left x.right x.eq_comp).trans
    (diagonal_start y.left y.right y.eq_comp).symm

end TauCeti.PathAlgebra.Position
