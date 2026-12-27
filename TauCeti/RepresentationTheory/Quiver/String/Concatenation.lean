/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.String.Directed
import TauCeti.Combinatorics.Quiver.Path.Cut

/-!
# Extending a string across a change of orientation

For an arbitrary ideal one has to test all newly created factors. When the last two
letters have opposite orientations only cancellation can obstruct the extension of a
string by another string of length one. This gives in particular the test for two
parallel arrows, including distinct loops at the same vertex. Two strings also
glue along any common segment using both orientations.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver
open _root_.Quiver.Path (isInfix_def not_isInfix_toPath_cons_reverse
  isInfix_comp_left isInfix_comp_right)

universe u v w

variable {k : Type w} [Semiring k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  {I : Ideal (pathAlgebra k Q)} {x a b c : Symmetrify Q} {p : Path x a}
  {e : a ⟶ b} {f : b ⟶ c}

/-- At a turn, the only new obstruction is returning along the same arrow. The
reverse-arrow count of one says that the last two letters have opposite signs. -/
theorem isString_cons_cons_iff_of_turn
    (ht : reverseArrowWeight e + reverseArrowWeight f = 1) :
    IsString I ((p.cons e).cons f) ↔ IsString I (p.cons e) ∧ IsString I f.toPath ∧
      (⟨c, f⟩ : Σ t : Symmetrify Q, b ⟶ t) ≠ ⟨a, reverse e⟩ := by
  constructor
  · intro h
    refine ⟨h.infix (isInfix_comp_right (p.cons e) f.toPath),
      h.infix (isInfix_comp_left (p.cons e) f.toPath), ?_⟩
    intro he
    cases he
    exact h.reduced e (isInfix_def.mpr ⟨p, .nil, rfl⟩)
  rintro ⟨hp, hf, hne⟩
  constructor
  · intro i j g hg
    rcases hg.lastPair with h | h | h
    · exact hp.reduced g h
    · exact hf.reduced g h
    · exact not_isInfix_toPath_cons_reverse hne g h
  · intro i j q hn hq
    rcases hq.lastPair with h | h | h
    · exact hp.direct q hn h
    · exact hf.direct q hn h
    · have hw := h.addWeight_reverseArrowWeight_eq_zero
      simp [Path.addWeight_cons, ht] at hw
  · intro i j q hn hq
    rcases hq.lastPair with h | h | h
    · exact hp.inverse q hn h
    · exact hf.inverse q hn h
    · have hr := h.reverse
      rw [Path.reverse_reverse] at hr
      have hw := hr.addWeight_reverseArrowWeight_eq_zero
      rw [Path.reverse, Path.reverse_toPath, Path.addWeight_comp, Path.addWeight_toPath,
        Path.addWeight_toPath] at hw
      have he := reverseArrowWeight_reverse_add e
      have hf := reverseArrowWeight_reverse_add f
      omega

/-- For parallel arrows, returning along a different arrow is allowed exactly when
both single letters survive. This applies also to two loops at one vertex. -/
theorem isString_toPos_toPath_cons_toNeg_iff {i j : Q} (u v : i ⟶ j) :
    IsString I (u.toPos.toPath.cons v.toNeg) ↔
      (ofArrow u : pathAlgebra k Q) ∉ I ∧ (ofArrow v : pathAlgebra k Q) ∉ I ∧ v ≠ u := by
  refine (isString_cons_cons_iff_of_turn (I := I) (p := .nil) (e := u.toPos)
    (f := v.toNeg) (by
      exact congrArg₂ (· + ·) (reverseArrowWeight_inl u) (reverseArrowWeight_inr v))).trans ?_
  refine and_congr (isString_toPos_iff I u) (and_congr (isString_toNeg_iff I v) ?_)
  exact not_congr ⟨fun h => Sum.inr.inj (Sigma.mk.inj h).2.eq, by rintro rfl; rfl⟩

/-- Glue two strings along a common part that is neither direct nor inverse.
Every forbidden factor would already lie in one of the strings. -/
theorem IsString.glue {d : Symmetrify Q} {p : Path a b} {q : Path b c} {r : Path c d}
    (h : IsString I (p.comp q)) (g : IsString I (q.comp r))
    (hd : ¬ ∃ x : Path (V := Q) b c, Symmetrify.of.mapPath x = q)
    (hi : ¬ ∃ x : Path (V := Q) c b, (Symmetrify.of.mapPath x).reverse = q) :
    IsString I ((p.comp q).comp r) where
  reduced _ _ e he := by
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

end TauCeti.PathAlgebra
