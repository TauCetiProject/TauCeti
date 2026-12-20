/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.String.Basic

/-!
# Strings up to formal inversion

An oriented string retains both endpoints. Passing to its class identifies the two
traversals of the same word. The length descends, and the length-zero classes are
indexed by the vertices. The lifting principle lets later constructions descend by
proving just the comparison with the reverse word.

## References

* M. C. R. Butler and C. M. Ringel, *Auslander–Reiten sequences with few middle terms
  and applications to string algebras* (1987), §3.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver

universe u v w

variable {k : Type w} [Semiring k] {Q : Type u} [Quiver.{v} Q] [Finite Q]

/-- A string with its endpoints and a choice of traversal. -/
abbrev OrientedString (I : Ideal (pathAlgebra k Q)) :=
  {p : Quiver.TotalPath (Symmetrify Q) // IsString I p.2.2}

namespace OrientedString

variable {I : Ideal (pathAlgebra k Q)}

/-- Invert the letters and read the word from the opposite end. -/
def reverse (p : OrientedString I) : OrientedString I :=
  ⟨p.val.reverse, by
    obtain ⟨⟨a, b, q⟩, h⟩ := p
    rw [Quiver.TotalPath.reverse_mk]
    exact h.reverse⟩

/-- The underlying indexed word is reversed, endpoints included. -/
@[simp]
theorem val_reverse (p : OrientedString I) : p.reverse.val = p.val.reverse := (rfl)

/-- Formal inversion interchanges the two traversals. -/
@[simp]
theorem reverse_reverse (p : OrientedString I) : p.reverse.reverse = p :=
  Subtype.ext (by simp)

/-- Identify a string only with itself and its formal inverse. -/
def inversionSetoid (I : Ideal (pathAlgebra k Q)) : Setoid (OrientedString I) where
  r p q := p = q ∨ p.reverse = q
  iseqv := by
    constructor
    · exact fun _ => Or.inl rfl
    · rintro p _ (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr p.reverse_reverse
    · rintro p _ _ (rfl | rfl) h
      · exact h
      · rcases h with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl p.reverse_reverse.symm

end OrientedString

/-- Unoriented strings of the given presentation. -/
abbrev StringClass (I : Ideal (pathAlgebra k Q)) :=
  Quotient (OrientedString.inversionSetoid I)

namespace StringClass

variable {I : Ideal (pathAlgebra k Q)}

/-- Forget the traversal of a string. -/
def mk (p : OrientedString I) : StringClass I := Quotient.mk _ p

/-- The quotient imposes exactly the two possible choices of traversal. -/
theorem mk_eq_mk_iff {p q : OrientedString I} : mk p = mk q ↔ p = q ∨ p.reverse = q :=
  Quotient.eq

/-- Either traversal gives the same class. -/
@[simp]
theorem mk_reverse (p : OrientedString I) : mk p.reverse = mk p :=
  mk_eq_mk_iff.mpr (Or.inr p.reverse_reverse)

/-- Descend any construction invariant under inversion. -/
def lift {β : Sort*} (f : OrientedString I → β) (hf : ∀ p, f p.reverse = f p) :
    StringClass I → β :=
  Quotient.lift f fun p q h => by
    rcases h with rfl | rfl
    · rfl
    · exact (hf p).symm

/-- Evaluation on a representative recovers the original construction. -/
@[simp]
theorem lift_mk {β : Sort*} (f : OrientedString I → β) (hf : ∀ p, f p.reverse = f p)
    (p : OrientedString I) : lift f hf (mk p) = f p := (rfl)

/-- The number of letters is independent of traversal. -/
def length : StringClass I → ℕ :=
  lift (fun p => p.val.2.2.length) (fun p => by
    rw [OrientedString.val_reverse, Quiver.TotalPath.length_reverse])

/-- Compute length on a representative. -/
@[simp]
theorem length_mk (p : OrientedString I) : (mk p).length = p.val.2.2.length := (rfl)

/-- The trivial string at a vertex. -/
def nil (I : Ideal (pathAlgebra k Q)) (a : Q) : StringClass I :=
  mk ⟨⟨a, a, .nil⟩, IsString.nil I a⟩

/-- A trivial string has no letters. -/
@[simp]
theorem length_nil (I : Ideal (pathAlgebra k Q)) (a : Q) : (nil I a).length = 0 := (rfl)

/-- Inversion does not identify distinct trivial strings. -/
@[simp]
theorem nil_eq_nil_iff {a b : Q} : nil I a = nil I b ↔ a = b := by
  constructor
  · intro h
    rcases mk_eq_mk_iff.mp h with he | he
    · exact congrArg Sigma.fst (congrArg Subtype.val he)
    · have hrev := congrArg Subtype.val he
      rw [OrientedString.val_reverse] at hrev
      have hnil := Quiver.TotalPath.reverse_mk (Path.nil : Path (Symmetrify.of.obj a)
        (Symmetrify.of.obj a))
      exact congrArg Sigma.fst (hnil.symm.trans hrev)
  · rintro rfl
    rfl

/-- The trivial strings exhaust the length-zero classes. -/
theorem length_eq_zero_iff (s : StringClass I) : s.length = 0 ↔ ∃ a : Q, s = nil I a := by
  constructor
  · induction s using Quotient.inductionOn with
    | _ p =>
      intro hp
      exact ⟨p.val.1, mk_eq_mk_iff.mpr (Or.inl (Subtype.ext
        (Quiver.TotalPath.eq_nil_iff.mpr ⟨rfl, hp⟩)))⟩
  · rintro ⟨a, rfl⟩
    exact length_nil I a

end StringClass

end TauCeti.PathAlgebra
