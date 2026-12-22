/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Band.Basic

/-!
# Band words up to rotation and inversion

The choice of starting vertex and direction is forgotten in two steps in the
equality criterion. One may reverse the traversal, then make a single cut.
For constructions with a parameter, the inversion comparison must also account
for the action on the parameter.

The quotient interface follows the one for finite strings in
`TauCeti.RepresentationTheory.Quiver.String.Inversion`.
See Butler and Ringel, *Auslander–Reiten sequences with few middle terms and
applications to string algebras* (1987), §3.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver

universe u v w

variable {k : Type w} [Semiring k] {Q : Type u} [Quiver.{v} Q] [Finite Q]

/-- A band word with starting vertex and traversal retained. -/
structure OrientedBand (I : Ideal (pathAlgebra k Q)) where
  /-- The vertex at which one period starts and ends. -/
  base : Symmetrify Q
  /-- One period, read in traversal order. -/
  word : Path base base
  /-- The period is primitive and can be repeated arbitrarily often. -/
  isBand : IsBand I word

namespace OrientedBand

variable {I : Ideal (pathAlgebra k Q)}

/-- Read a period backwards, inverting every letter. -/
def reverse (p : OrientedBand I) : OrientedBand I :=
  ⟨p.base, p.word.reverse, p.isBand.reverse⟩

@[simp]
theorem reverse_base (p : OrientedBand I) : p.reverse.base = p.base := (rfl)

@[simp]
theorem reverse_word (p : OrientedBand I) :
    p.reverse.word =
      p.word.reverse.cast p.reverse_base.symm p.reverse_base.symm := (rfl)

@[simp]
theorem reverse_mk {a : Symmetrify Q} (x : Path a a) (h : IsBand I x) :
    reverse (⟨a, x, h⟩ : OrientedBand I) = ⟨a, x.reverse, h.reverse⟩ := (rfl)

private theorem eq_of_word_eq {a : Symmetrify Q} {x y : Path a a}
    {hx : IsBand I x} {hy : IsBand I y} (e : x = y) :
    (⟨a, x, hx⟩ : OrientedBand I) = ⟨a, y, hy⟩ := by
  subst y
  rfl

@[simp↓]
theorem reverse_reverse (p : OrientedBand I) : p.reverse.reverse = p := by
  obtain ⟨a, x, h⟩ := p
  rw [reverse_mk, reverse_mk]
  exact eq_of_word_eq (Path.reverse_reverse x)

/-- Change the starting point to the cut specified by two complementary paths. -/
def rotate {a b : Symmetrify Q} (x : Path a b) (y : Path b a)
    (h : IsBand I (x.comp y)) : OrientedBand I :=
  ⟨b, y.comp x, h.rotate (Path.IsRotation.isRotation_iff.mpr ⟨x, y, rfl, rfl⟩)⟩

@[simp↓]
theorem rotate_base {a b : Symmetrify Q} (x : Path a b) (y : Path b a)
    (h : IsBand I (x.comp y)) : (rotate x y h).base = b := (rfl)

@[simp↓]
theorem rotate_word {a b : Symmetrify Q} (x : Path a b) (y : Path b a)
    (h : IsBand I (x.comp y)) :
    (rotate x y h).word =
      (y.comp x).cast (rotate_base x y h).symm (rotate_base x y h).symm := (rfl)

@[simp]
theorem rotate_eq {a b : Symmetrify Q} (x : Path a b) (y : Path b a)
    (h : IsBand I (x.comp y)) :
    rotate x y h =
      ⟨b, y.comp x, h.rotate (Path.IsRotation.isRotation_iff.mpr ⟨x, y, rfl, rfl⟩)⟩ := (rfl)

/-- Identify a rotation of either traversal with the original band. -/
def bandSetoid (I : Ideal (pathAlgebra k Q)) : Setoid (OrientedBand I) where
  r p q := p.word.IsRotation q.word ∨ p.word.reverse.IsRotation q.word
  iseqv := by
    refine ⟨fun p => Or.inl (Path.IsRotation.refl p.word), ?_, ?_⟩
    · intro p q h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by simpa only [Path.reverse_reverse] using h.symm.reverse)
    · intro p q r h g
      rcases g with g | g
      · exact h.imp (fun e => e.trans g) (fun e => e.trans g)
      · rcases h with h | h
        · exact Or.inr (h.reverse.trans g)
        · exact Or.inl (by simpa only [Path.reverse_reverse] using h.reverse.trans g)

theorem bandSetoid_r_iff {p q : OrientedBand I} :
    (bandSetoid I).r p q ↔ p.word.IsRotation q.word ∨ p.word.reverse.IsRotation q.word :=
  Iff.rfl

end OrientedBand

/-- Cyclic band words up to formal inversion. -/
abbrev BandClass (I : Ideal (pathAlgebra k Q)) :=
  Quotient (OrientedBand.bandSetoid I)

namespace BandClass

variable {I : Ideal (pathAlgebra k Q)}

/-- Forget the starting point and the direction. -/
def mk (p : OrientedBand I) : BandClass I := Quotient.mk _ p

theorem mk_surjective : Function.Surjective (mk (I := I)) :=
  Quotient.mk_surjective

/-- Equality requires at most one inversion and one rotation. -/
theorem mk_eq_mk_iff {p q : OrientedBand I} :
    mk p = mk q ↔ p.word.IsRotation q.word ∨ p.word.reverse.IsRotation q.word :=
  Quotient.eq.trans OrientedBand.bandSetoid_r_iff

-- Forget the traversal and cut before reverse_mk or rotate_eq expands the representative.
@[simp↓]
theorem mk_reverse (p : OrientedBand I) : mk p.reverse = mk p :=
  (mk_eq_mk_iff.mpr (Or.inr (Path.IsRotation.refl p.word.reverse)) :
    mk p = mk p.reverse).symm

@[simp↓]
theorem mk_rotate {a b : Symmetrify Q} (x : Path a b) (y : Path b a)
    (h : IsBand I (x.comp y)) :
    mk (OrientedBand.rotate x y h) = mk ⟨a, x.comp y, h⟩ :=
  mk_eq_mk_iff.mpr (Or.inl (Path.IsRotation.isRotation_iff.mpr ⟨y, x, rfl, rfl⟩))

/-- Descend a function by checking rotation and inversion separately. -/
def lift {β : Sort*} (f : OrientedBand I → β)
    (rot : ∀ p q : OrientedBand I, p.word.IsRotation q.word → f p = f q)
    (inv : ∀ p, f p.reverse = f p) : BandClass I → β :=
  Quotient.lift f fun p q h => by
    rcases OrientedBand.bandSetoid_r_iff.mp h with h | h
    · exact rot p q h
    · exact (inv p).symm.trans (rot p.reverse q h)

@[simp]
theorem lift_mk {β : Sort*} (f : OrientedBand I → β)
    (rot : ∀ p q : OrientedBand I, p.word.IsRotation q.word → f p = f q)
    (inv : ∀ p, f p.reverse = f p) (p : OrientedBand I) :
    lift f rot inv (mk p) = f p := (rfl)

/-- The number of letters in one primitive period. -/
def length : BandClass I → ℕ :=
  lift (fun p => p.word.length) (fun _ _ h => h.length_eq)
    (fun p => Path.length_reverse p.word)

@[simp]
theorem length_mk (p : OrientedBand I) : (mk p).length = p.word.length := (rfl)

theorem length_pos (b : BandClass I) : 0 < b.length := by
  obtain ⟨p, rfl⟩ := mk_surjective b
  rw [length_mk]
  exact Nat.pos_of_ne_zero p.isBand.length_ne_zero

end BandClass

end TauCeti.PathAlgebra
