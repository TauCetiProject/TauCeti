/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.String.Basic
public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Basic
import TauCeti.RepresentationTheory.Quiver.Symmetrify
import TauCeti.SetTheory.Cardinal.Finite

/-!
# One-letter extensions of finite strings

Under the special biserial branch and continuation bounds, a nonempty word has at most
one extension of each orientation at either end. At most two arrows enter and at most
two leave each vertex. Each arrow has at most one surviving successor and predecessor.

Continuing in the same orientation uses uniqueness of a surviving product. Changing
orientation uses the branch bound, since returning along the very same arrow cancels.
We count arrows together with their other endpoints, so parallel arrows count separately.

See Butler and Ringel, *Auslander–Reiten sequences with few middle terms and
applications to string algebras*, §3.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver
open _root_.Quiver.Path (isInfix_def isInfix_comp_left)

universe u v w

variable {Q : Type u} [Quiver.{v} Q] {a b c : Q}

variable {k : Type w} [Semiring k] [Finite Q] {I : Ideal (pathAlgebra k Q)}

/-- A direct continuation can only use a surviving product, in path algebra order. -/
theorem IsString.ofArrow_mul_ofArrow_notMem {x : Symmetrify Q}
    {p : Path x (Symmetrify.of.obj a)} {e : a ⟶ b} {f : b ⟶ c}
    (h : IsString I ((p.cons e.toPos).cons f.toPos)) :
    (ofArrow f : pathAlgebra k Q) * ofArrow e ∉ I := by
  rw [ofArrow_mul_ofArrow]
  refine h.direct (e.toPath.cons f) (by simp) ?_
  rw [Symmetrify.of_mapPath_toPath_cons]
  exact isInfix_comp_left p _

/-- Two consecutive inverse letters test the original product in reverse order. -/
theorem IsString.ofArrow_mul_ofArrow_notMem_of_inverse {x : Symmetrify Q}
    {p : Path x (Symmetrify.of.obj c)} {e : a ⟶ b} {f : b ⟶ c}
    (h : IsString I ((p.cons f.toNeg).cons e.toNeg)) :
    (ofArrow f : pathAlgebra k Q) * ofArrow e ∉ I := by
  rw [ofArrow_mul_ofArrow]
  refine h.inverse (e.toPath.cons f) (by simp) ?_
  rw [Symmetrify.reverse_of_mapPath_toPath_cons]
  exact isInfix_comp_left p _

/-- Direct right extensions indexed by their target and arrow. -/
abbrev RightDirectExtension (I : Ideal (pathAlgebra k Q)) {x : Symmetrify Q}
    (p : Path x (Symmetrify.of.obj b)) :=
  {f : Σ c : Q, b ⟶ c // IsString I (p.cons f.2.toPos)}

/-- Inverse right extensions indexed by the source and arrow before inversion. -/
abbrev RightInverseExtension (I : Ideal (pathAlgebra k Q)) {x : Symmetrify Q}
    (p : Path x (Symmetrify.of.obj b)) :=
  {f : Σ c : Q, c ⟶ b // IsString I (p.cons f.2.toNeg)}

/-- All one-letter extensions on the right, distinguished by orientation. -/
abbrev RightExtension (I : Ideal (pathAlgebra k Q)) {x : Symmetrify Q}
    (p : Path x (Symmetrify.of.obj b)) :=
  RightDirectExtension I p ⊕ RightInverseExtension I p

variable {x : Symmetrify Q}

/-- With at most two outgoing arrows at the final vertex and `HasUniqueSuccessor`,
a nonempty word has at most one direct right extension. -/
theorem subsingleton_rightDirectExtension (hb : ENat.card (Σ c : Q, b ⟶ c) ≤ 2)
    (hs : HasUniqueSuccessor I)
    {p : Path x (Symmetrify.of.obj b)} (hp : p.length ≠ 0) :
    Subsingleton (RightDirectExtension I p) := by
  cases p with
  | nil => exact (hp rfl).elim
  | @cons i j p e =>
    cases e with
    | inl e =>
      exact Subsingleton.intro fun f g => Subtype.ext (Subtype.mk.inj
        ((hs e).elim ⟨f.val, f.property.ofArrow_mul_ofArrow_notMem⟩
          ⟨g.val, g.property.ofArrow_mul_ofArrow_notMem⟩))
    | inr e =>
      apply ENat.subsingleton_subtype_of_card_le_two hb ⟨i, e⟩
      exact fun h => Path.isReduced_iff.mp h.reduced e.toNeg (isInfix_def.mpr ⟨p, .nil, rfl⟩)

/-- With at most two incoming arrows at the final vertex and `HasUniquePredecessor`,
a nonempty word has at most one inverse right extension. -/
theorem subsingleton_rightInverseExtension (hb : ENat.card (Σ c : Q, c ⟶ b) ≤ 2)
    (hp' : HasUniquePredecessor I)
    {p : Path x (Symmetrify.of.obj b)} (hp : p.length ≠ 0) :
    Subsingleton (RightInverseExtension I p) := by
  cases p with
  | nil => exact (hp rfl).elim
  | @cons i j p e =>
    cases e with
    | inl e =>
      apply ENat.subsingleton_subtype_of_card_le_two hb ⟨i, e⟩
      exact fun h => Path.isReduced_iff.mp h.reduced e.toPos (isInfix_def.mpr ⟨p, .nil, rfl⟩)
    | inr e =>
      exact Subsingleton.intro fun f g => Subtype.ext (Subtype.mk.inj
        ((hp' e).elim ⟨f.val, f.property.ofArrow_mul_ofArrow_notMem_of_inverse⟩
          ⟨g.val, g.property.ofArrow_mul_ofArrow_notMem_of_inverse⟩))

/-- A direct left extension traverses the added arrow first. -/
abbrev LeftDirectExtension (I : Ideal (pathAlgebra k Q)) {x : Symmetrify Q}
    (p : Path (Symmetrify.of.obj b) x) :=
  {f : Σ c : Q, c ⟶ b // IsString I (f.2.toPos.toPath.comp p)}

/-- An inverse left extension starts at the target of the original arrow. -/
abbrev LeftInverseExtension (I : Ideal (pathAlgebra k Q)) {x : Symmetrify Q}
    (p : Path (Symmetrify.of.obj b) x) :=
  {f : Σ c : Q, b ⟶ c // IsString I (f.2.toNeg.toPath.comp p)}

/-- All one-letter extensions on the left, distinguished by orientation. -/
abbrev LeftExtension (I : Ideal (pathAlgebra k Q)) {x : Symmetrify Q}
    (p : Path (Symmetrify.of.obj b) x) :=
  LeftDirectExtension I p ⊕ LeftInverseExtension I p

/-- Reading a left extension backwards moves the new letter to the right. -/
theorem isString_toPath_comp_iff {i j l : Symmetrify Q} (e : i ⟶ j) (p : Path j l) :
    IsString I (e.toPath.comp p) ↔ IsString I (p.reverse.cons (reverse e)) := by
  rw [← IsString.reverse_iff (p := e.toPath.comp p), Path.reverse_comp, Path.reverse_toPath,
    Path.comp_toPath_eq_cons]

/-- Inversion identifies direct left extensions with inverse right extensions. -/
def leftDirectExtensionEquivRightInverseExtension
    (I : Ideal (pathAlgebra k Q)) (p : Path (Symmetrify.of.obj b) x) :
    LeftDirectExtension I p ≃ RightInverseExtension I p.reverse :=
  Equiv.subtypeEquivRight fun f => isString_toPath_comp_iff f.2.toPos p

/-- Inversion identifies inverse left extensions with direct right extensions. -/
def leftInverseExtensionEquivRightDirectExtension
    (I : Ideal (pathAlgebra k Q)) (p : Path (Symmetrify.of.obj b) x) :
    LeftInverseExtension I p ≃ RightDirectExtension I p.reverse :=
  Equiv.subtypeEquivRight fun f => isString_toPath_comp_iff f.2.toNeg p

@[simp]
theorem leftDirectExtensionEquivRightInverseExtension_apply_val
    (I : Ideal (pathAlgebra k Q))
    (p : Path (Symmetrify.of.obj b) x) (f : LeftDirectExtension I p) :
    (leftDirectExtensionEquivRightInverseExtension I p f).val = f.val := (rfl)

@[simp]
theorem leftDirectExtensionEquivRightInverseExtension_symm_apply_val
    (I : Ideal (pathAlgebra k Q))
    (p : Path (Symmetrify.of.obj b) x) (f : RightInverseExtension I p.reverse) :
    ((leftDirectExtensionEquivRightInverseExtension I p).symm f).val = f.val := (rfl)

@[simp]
theorem leftInverseExtensionEquivRightDirectExtension_apply_val
    (I : Ideal (pathAlgebra k Q))
    (p : Path (Symmetrify.of.obj b) x) (f : LeftInverseExtension I p) :
    (leftInverseExtensionEquivRightDirectExtension I p f).val = f.val := (rfl)

@[simp]
theorem leftInverseExtensionEquivRightDirectExtension_symm_apply_val
    (I : Ideal (pathAlgebra k Q))
    (p : Path (Symmetrify.of.obj b) x) (f : RightDirectExtension I p.reverse) :
    ((leftInverseExtensionEquivRightDirectExtension I p).symm f).val = f.val := (rfl)

/-- With at most two incoming arrows at the initial vertex and `HasUniquePredecessor`,
a nonempty word has at most one direct left extension. -/
theorem subsingleton_leftDirectExtension (hb : ENat.card (Σ c : Q, c ⟶ b) ≤ 2)
    (hpred : HasUniquePredecessor I)
    {p : Path (Symmetrify.of.obj b) x} (hp : p.length ≠ 0) :
    Subsingleton (LeftDirectExtension I p) :=
  (leftDirectExtensionEquivRightInverseExtension I p).subsingleton_congr.mpr
    (subsingleton_rightInverseExtension hb hpred (by simpa using hp))

/-- With at most two outgoing arrows at the initial vertex and `HasUniqueSuccessor`,
a nonempty word has at most one inverse left extension. -/
theorem subsingleton_leftInverseExtension (hb : ENat.card (Σ c : Q, b ⟶ c) ≤ 2)
    (hs : HasUniqueSuccessor I)
    {p : Path (Symmetrify.of.obj b) x} (hp : p.length ≠ 0) :
    Subsingleton (LeftInverseExtension I p) :=
  (leftInverseExtensionEquivRightDirectExtension I p).subsingleton_congr.mpr
    (subsingleton_rightDirectExtension hb hs (by simpa using hp))

/-- Under `HasTwoBranches` and `HasUniqueContinuation`, a nonempty word has at most two
right extensions to strings. -/
theorem card_rightExtension_le_two (hb : HasTwoBranches Q) (hu : HasUniqueContinuation I)
    {p : Path x (Symmetrify.of.obj b)} (hp : p.length ≠ 0) :
    ENat.card (RightExtension I p) ≤ 2 := by
  have := subsingleton_rightDirectExtension (hb.outgoing b) hu.successor hp
  have := subsingleton_rightInverseExtension (hb.incoming b) hu.predecessor hp
  rw [RightExtension, ENat.card_sum]
  exact add_le_add ENat.card_le_one ENat.card_le_one

/-- Under `HasTwoBranches` and `HasUniqueContinuation`, a nonempty word has at most two
left extensions to strings. -/
theorem card_leftExtension_le_two (hb : HasTwoBranches Q) (hu : HasUniqueContinuation I)
    {p : Path (Symmetrify.of.obj b) x} (hp : p.length ≠ 0) :
    ENat.card (LeftExtension I p) ≤ 2 := by
  have := subsingleton_leftDirectExtension (hb.incoming b) hu.predecessor hp
  have := subsingleton_leftInverseExtension (hb.outgoing b) hu.successor hp
  rw [LeftExtension, ENat.card_sum]
  exact add_le_add ENat.card_le_one ENat.card_le_one

end TauCeti.PathAlgebra
