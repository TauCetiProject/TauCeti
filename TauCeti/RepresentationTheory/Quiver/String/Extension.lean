/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.String.Basic
public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Basic
import TauCeti.SetTheory.Cardinal.NatCard

/-!
# One-letter extensions of finite strings

For a nonempty word there is at most one extension of each orientation at either end.
Continuing in the same orientation uses uniqueness of a surviving product. Changing
orientation uses the branch bound, since returning along the very same arrow cancels.
We count arrows together with their other endpoints, so parallel arrows count separately.

See Butler and Ringel, *Auslander–Reiten sequences with few middle terms and
applications to string algebras*, §3.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver
open _root_.Quiver.Path (isWordFactor_def)

universe u v w

variable {k : Type w} [Semiring k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  {I : Ideal (pathAlgebra k Q)} {a b c : Q}

/-- A direct continuation can only use a surviving product, in path algebra order. -/
theorem IsString.ofArrow_mul_ofArrow_notMem {x : Symmetrify Q}
    {p : Path x (Symmetrify.of.obj a)} {e : a ⟶ b} {f : b ⟶ c}
    (h : IsString I ((p.cons e.toPos).cons f.toPos)) :
    (ofArrow f : pathAlgebra k Q) * ofArrow e ∉ I := by
  rw [ofArrow_mul_ofArrow]
  refine h.direct (e.toPath.cons f) (by simp) (isWordFactor_def.mpr ⟨p, .nil, ?_⟩)
  -- The inclusion is the identity on vertices, so endpoints in the double
  -- are definitionally equal to the original vertices during these rewrites.
  erw [Prefunctor.mapPath_cons, Prefunctor.mapPath_toPath, Path.comp_nil,
    Path.comp_cons, Path.comp_toPath_eq_cons, Symmetrify.of_map, Symmetrify.of_map]
  rfl

/-- Two consecutive inverse letters test the original product in reverse order. -/
theorem IsString.ofArrow_mul_ofArrow_notMem_of_inverse {x : Symmetrify Q}
    {p : Path x (Symmetrify.of.obj c)} {e : a ⟶ b} {f : b ⟶ c}
    (h : IsString I ((p.cons f.toNeg).cons e.toNeg)) :
    (ofArrow f : pathAlgebra k Q) * ofArrow e ∉ I := by
  rw [ofArrow_mul_ofArrow]
  refine h.inverse (e.toPath.cons f) (by simp) (isWordFactor_def.mpr ⟨p, .nil, ?_⟩)
  -- The inclusion is the identity on vertices, so endpoints in the double
  -- are definitionally equal to the original vertices during these rewrites.
  erw [Prefunctor.mapPath_cons, Prefunctor.mapPath_toPath, Path.reverse, Path.reverse_toPath,
    Path.comp_nil, ← Path.comp_assoc, Path.comp_toPath_eq_cons, Path.comp_toPath_eq_cons,
    Symmetrify.of_map, Symmetrify.of_map, symmetrify_reverse, symmetrify_reverse]
  rfl

/-- Direct right extensions indexed by their target and arrow. -/
abbrev RightDirect (I : Ideal (pathAlgebra k Q)) {x : Symmetrify Q}
    (p : Path x (Symmetrify.of.obj b)) :=
  {f : Σ c : Q, b ⟶ c // IsString I (p.cons f.2.toPos)}

/-- Inverse right extensions indexed by the source and arrow before inversion. -/
abbrev RightInverse (I : Ideal (pathAlgebra k Q)) {x : Symmetrify Q}
    (p : Path x (Symmetrify.of.obj b)) :=
  {f : Σ c : Q, c ⟶ b // IsString I (p.cons f.2.toNeg)}

variable {x : Symmetrify Q}

/-- Direct right extensions are unique for a nonempty word. -/
theorem subsingleton_rightDirect (hb : ENat.card (Σ c : Q, b ⟶ c) ≤ 2)
    (hs : HasUniqueSuccessor I)
    {p : Path x (Symmetrify.of.obj b)} (hp : p.length ≠ 0) : Subsingleton (RightDirect I p) := by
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
      exact fun h => h.reduced e.toNeg (isWordFactor_def.mpr ⟨p, .nil, rfl⟩)

/-- Inverse right extensions are unique for a nonempty word. -/
theorem subsingleton_rightInverse (hb : ENat.card (Σ c : Q, c ⟶ b) ≤ 2)
    (hp' : HasUniquePredecessor I)
    {p : Path x (Symmetrify.of.obj b)} (hp : p.length ≠ 0) : Subsingleton (RightInverse I p) := by
  cases p with
  | nil => exact (hp rfl).elim
  | @cons i j p e =>
    cases e with
    | inl e =>
      apply ENat.subsingleton_subtype_of_card_le_two hb ⟨i, e⟩
      exact fun h => h.reduced e.toPos (isWordFactor_def.mpr ⟨p, .nil, rfl⟩)
    | inr e =>
      exact Subsingleton.intro fun f g => Subtype.ext (Subtype.mk.inj
        ((hp' e).elim ⟨f.val, f.property.ofArrow_mul_ofArrow_notMem_of_inverse⟩
          ⟨g.val, g.property.ofArrow_mul_ofArrow_notMem_of_inverse⟩))

/-- A direct left extension traverses the added arrow first. -/
abbrev LeftDirect (I : Ideal (pathAlgebra k Q)) {x : Symmetrify Q}
    (p : Path (Symmetrify.of.obj b) x) :=
  {f : Σ c : Q, c ⟶ b // IsString I (f.2.toPos.toPath.comp p)}

/-- An inverse left extension starts at the target of the original arrow. -/
abbrev LeftInverse (I : Ideal (pathAlgebra k Q)) {x : Symmetrify Q}
    (p : Path (Symmetrify.of.obj b) x) :=
  {f : Σ c : Q, b ⟶ c // IsString I (f.2.toNeg.toPath.comp p)}

/-- Reading a left extension backwards moves the new letter to the right. -/
theorem isString_toPath_comp_iff {i j l : Symmetrify Q} (e : i ⟶ j) (p : Path j l) :
    IsString I (e.toPath.comp p) ↔ IsString I (p.reverse.cons (reverse e)) := by
  rw [← IsString.reverse_iff (p := e.toPath.comp p), Path.reverse_comp, Path.reverse_toPath,
    Path.comp_toPath_eq_cons]

/-- Inversion identifies direct left extensions with inverse right extensions. -/
def leftDirectEquivRightInverse (I : Ideal (pathAlgebra k Q)) (p : Path (Symmetrify.of.obj b) x) :
    LeftDirect I p ≃ RightInverse I p.reverse :=
  Equiv.subtypeEquivRight fun f => isString_toPath_comp_iff f.2.toPos p

/-- Inversion identifies inverse left extensions with direct right extensions. -/
def leftInverseEquivRightDirect (I : Ideal (pathAlgebra k Q)) (p : Path (Symmetrify.of.obj b) x) :
    LeftInverse I p ≃ RightDirect I p.reverse :=
  Equiv.subtypeEquivRight fun f => isString_toPath_comp_iff f.2.toNeg p

@[simp]
theorem leftDirectEquivRightInverse_apply_val (I : Ideal (pathAlgebra k Q))
    (p : Path (Symmetrify.of.obj b) x) (f : LeftDirect I p) :
    (leftDirectEquivRightInverse I p f).val = f.val := (rfl)

@[simp]
theorem leftDirectEquivRightInverse_symm_apply_val (I : Ideal (pathAlgebra k Q))
    (p : Path (Symmetrify.of.obj b) x) (f : RightInverse I p.reverse) :
    ((leftDirectEquivRightInverse I p).symm f).val = f.val := (rfl)

@[simp]
theorem leftInverseEquivRightDirect_apply_val (I : Ideal (pathAlgebra k Q))
    (p : Path (Symmetrify.of.obj b) x) (f : LeftInverse I p) :
    (leftInverseEquivRightDirect I p f).val = f.val := (rfl)

@[simp]
theorem leftInverseEquivRightDirect_symm_apply_val (I : Ideal (pathAlgebra k Q))
    (p : Path (Symmetrify.of.obj b) x) (f : RightDirect I p.reverse) :
    ((leftInverseEquivRightDirect I p).symm f).val = f.val := (rfl)

/-- At most one direct letter can precede a nonempty word. -/
theorem subsingleton_leftDirect (hb : ENat.card (Σ c : Q, c ⟶ b) ≤ 2)
    (hpred : HasUniquePredecessor I)
    {p : Path (Symmetrify.of.obj b) x} (hp : p.length ≠ 0) : Subsingleton (LeftDirect I p) :=
  (leftDirectEquivRightInverse I p).subsingleton_congr.mpr
    (subsingleton_rightInverse hb hpred (by simpa using hp))

/-- At most one inverse letter can precede a nonempty word. -/
theorem subsingleton_leftInverse (hb : ENat.card (Σ c : Q, b ⟶ c) ≤ 2)
    (hs : HasUniqueSuccessor I)
    {p : Path (Symmetrify.of.obj b) x} (hp : p.length ≠ 0) : Subsingleton (LeftInverse I p) :=
  (leftInverseEquivRightDirect I p).subsingleton_congr.mpr
    (subsingleton_rightDirect hb hs (by simpa using hp))

/-- A nonempty word has at most two right extensions to strings. -/
theorem card_rightExtensions_le_two (hb : HasTwoBranches Q) (hu : HasUniqueContinuation I)
    {p : Path x (Symmetrify.of.obj b)} (hp : p.length ≠ 0) :
    ENat.card (RightDirect I p ⊕ RightInverse I p) ≤ 2 := by
  have := subsingleton_rightDirect (hb.outgoing b) hu.successor hp
  have := subsingleton_rightInverse (hb.incoming b) hu.predecessor hp
  rw [ENat.card_sum]
  exact add_le_add ENat.card_le_one ENat.card_le_one

/-- A nonempty word has at most two left extensions to strings. -/
theorem card_leftExtensions_le_two (hb : HasTwoBranches Q) (hu : HasUniqueContinuation I)
    {p : Path (Symmetrify.of.obj b) x} (hp : p.length ≠ 0) :
    ENat.card (LeftDirect I p ⊕ LeftInverse I p) ≤ 2 := by
  have := subsingleton_leftDirect (hb.incoming b) hu.predecessor hp
  have := subsingleton_leftInverse (hb.outgoing b) hu.successor hp
  rw [ENat.card_sum]
  exact add_le_add ENat.card_le_one ENat.card_le_one

end TauCeti.PathAlgebra
