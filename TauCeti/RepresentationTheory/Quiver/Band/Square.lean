/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Quiver.LoopPower
public import TauCeti.RepresentationTheory.Quiver.String.Basic
import TauCeti.Combinatorics.Quiver.Path.Cut
import TauCeti.RepresentationTheory.Quiver.Symmetrify

/-!
# Testing powers of a word on two turns

A factor crossing both cuts in three consecutive parts contains the middle
part. If the middle part uses both orientations, such a factor cannot be a
direct or inverse path. Nor can it be a cancellation, which has length two.
Consequently two overlapping strings glue across any such middle part.
-/

public section

namespace TauCeti.PathAlgebra.IsString

open _root_.Quiver

universe u v w

variable {k : Type w} [Semiring k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  {I : Ideal (pathAlgebra k Q)} {a b c d : Symmetrify Q}

/-- Glue two strings along a common part that is neither direct nor inverse.
Every forbidden factor would already lie in one of the strings. -/
theorem glue {p : Path a b} {q : Path b c} {r : Path c d}
    (h : IsString I (p.comp q)) (g : IsString I (q.comp r))
    (hd : ¬ ∃ x : Path (V := Q) b c, Symmetrify.of.mapPath x = q)
    (hi : ¬ ∃ x : Path (V := Q) c b, (Symmetrify.of.mapPath x).reverse = q) :
    IsString I ((p.comp q).comp r) where
  reduced e he := by
    rcases he.triple with h₁ | h₂ | ⟨_, hl⟩
    · exact h.reduced e h₁
    · exact g.reduced e h₂
    · rw [Path.length_cons, Path.length_toPath] at hl
      have hzero : q.length = 0 := by omega
      obtain rfl := q.eq_of_length_zero hzero
      obtain rfl := q.eq_nil_of_length_zero hzero
      exact hd ⟨.nil, rfl⟩
  direct x hx he := by
    rcases he.triple with h₁ | h₂ | ⟨hf, _⟩
    · exact h.direct x hx h₁
    · exact g.direct x hx h₂
    · exact (hd (q.addWeight_reverseArrowWeight_eq_zero_iff.mp
        hf.addWeight_reverseArrowWeight_eq_zero)).elim
  inverse x hx he := by
    rcases he.triple with h₁ | h₂ | ⟨hf, _⟩
    · exact h.inverse x hx h₁
    · exact g.inverse x hx h₂
    · have hr := hf.reverse
      rw [Path.reverse_reverse] at hr
      obtain ⟨y, hy⟩ := q.reverse.addWeight_reverseArrowWeight_eq_zero_iff.mp
        hr.addWeight_reverseArrowWeight_eq_zero
      exact (hi ⟨y, (congrArg Path.reverse hy).trans (Path.reverse_reverse q)⟩).elim

/-- For a closed word using both orientations, testing its square suffices
to show that every power is a string. No admissibility assumption is needed. -/
theorem loopPow_of_square {p : Path a a}
    (h : IsString I (p.comp p)) (hd : ¬ ∃ q : Path (V := Q) a a, Symmetrify.of.mapPath q = p)
    (hi : ¬ ∃ q : Path (V := Q) a a, (Symmetrify.of.mapPath q).reverse = p) (n : ℕ) :
    IsString I (p.loopPow n) := by
  induction n with
  | zero => rw [Path.loopPow_zero]; exact nil I a
  | succ n ih =>
    cases n with
    | zero => rw [Path.loopPow_one]; exact h.prefix
    | succ n =>
      rw [Path.loopPow_succ] at ih
      rw [Path.loopPow_succ, Path.loopPow_succ]
      exact ih.glue h hd hi

end TauCeti.PathAlgebra.IsString
