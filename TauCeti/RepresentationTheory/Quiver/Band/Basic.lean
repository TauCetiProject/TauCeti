/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.String.Periodic

/-!
# Band words

Following Butler and Ringel, *Auslander–Reiten sequences with few middle terms
and applications to string algebras* (1987), §3, a band word is a primitive closed
word whose powers are strings. Primitivity already excludes the empty word.
When the ideal contains all sufficiently long paths, it suffices to check the
square, both orientations and primitivity. We retain the base point and traversal.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver
open _root_.Quiver.Path (IsInfix isInfix_comp_left)

universe u v w

variable {k : Type w} [Semiring k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  {I : Ideal (pathAlgebra k Q)} {a b : Symmetrify Q} {p : Path a a} {q : Path b b}

/-- A based band word before taking rotations and formal inverses. -/
structure IsBand (I : Ideal (pathAlgebra k Q)) {a : Symmetrify Q} (p : Path a a) : Prop where
  /-- The displayed period is not a proper power. -/
  primitive : p.IsPrimitiveLoop
  /-- Every finite number of complete turns is a string. -/
  powers : ∀ n, IsString I (p.loopPow n)

namespace IsBand

theorem length_ne_zero (h : IsBand I p) : p.length ≠ 0 :=
  h.primitive.length_ne_zero

theorem isString (h : IsBand I p) : IsString I p := by
  simpa only [Path.loopPow_one] using h.powers 1

/-- Changing the starting vertex of a band word preserves the band condition. -/
theorem rotate (h : IsBand I p) (hr : p.IsRotation q) : IsBand I q :=
  ⟨h.primitive.rotate hr, IsString.loopPow_rotate h.powers hr⟩

/-- Formal inversion of a band word gives a band word. -/
theorem reverse (h : IsBand I p) : IsBand I p.reverse where
  primitive := h.primitive.reverse
  powers n := by simpa only [Path.reverse_loopPow] using (h.powers n).reverse

/-- A word is a band word exactly when its formal inverse is. -/
@[simp]
theorem reverse_iff : IsBand I p.reverse ↔ IsBand I p :=
  ⟨fun h => by simpa only [Path.reverse_reverse] using h.reverse, reverse⟩

end IsBand

/-- The empty path cannot be a band word. -/
@[simp]
theorem not_isBand_nil : ¬ IsBand I (Path.nil : Path a a) :=
  fun h => h.length_ne_zero rfl

/-- If the ideal contains all sufficiently long paths, a primitive loop is a band
word exactly when it uses both orientations and its square is a string. -/
theorem isBand_iff_of_exists_ofPath_mem
    (hI : ∃ N, ∀ x : Quiver.TotalPath Q, N ≤ x.2.2.length → ofPath x ∈ I) :
    IsBand I p ↔ p.IsPrimitiveLoop ∧ IsString I (p.comp p) ∧
      (¬ ∃ q : Path (V := Q) a a, Symmetrify.of.mapPath q = p) ∧
      (¬ ∃ q : Path (V := Q) a a, (Symmetrify.of.mapPath q).reverse = p) :=
  ⟨fun h => ⟨h.primitive,
    (isString_loopPow_iff_of_exists_ofPath_mem hI h.length_ne_zero).mp h.powers⟩,
    fun ⟨hp, hs, hd, hi⟩ => ⟨hp, hs.loopPow_of_square hd hi⟩⟩

/-- A mixed loop whose square is a string contains a band based at the same vertex. -/
theorem IsString.exists_isBand_of_square (h : IsString I (p.comp p))
    (hd : ¬ ∃ x : Path (V := Q) a a, Symmetrify.of.mapPath x = p)
    (hi : ¬ ∃ x : Path (V := Q) a a, (Symmetrify.of.mapPath x).reverse = p) :
    ∃ q : Path a a, IsBand I q ∧ IsInfix q p := by
  induction hl : p.length using Nat.strong_induction_on generalizing p with
  | ind l ih =>
    by_cases hp : p.IsPrimitiveLoop
    · exact ⟨p, ⟨hp, h.loopPow_of_square hd hi⟩, .refl _⟩
    rw [Path.isPrimitiveLoop_iff] at hp
    push Not at hp
    obtain ⟨q, n, rfl⟩ := hp
    have hqd : ¬ ∃ x : Path (V := Q) a a, Symmetrify.of.mapPath x = q := by
      rintro ⟨x, rfl⟩
      exact hd ⟨x.loopPow (n + 2), Prefunctor.mapPath_loopPow ..⟩
    have hqi : ¬ ∃ x : Path (V := Q) a a, (Symmetrify.of.mapPath x).reverse = q := by
      rintro ⟨x, rfl⟩
      exact hi ⟨x.loopPow (n + 2),
        (congrArg Path.reverse (Prefunctor.mapPath_loopPow Symmetrify.of x _)).trans
          (Path.reverse_loopPow ..)⟩
    have hpos : q.length ≠ 0 := fun e => hqd ⟨.nil, (q.eq_nil_of_length_zero e).symm⟩
    have hlt : q.length < l := by
      rw [Path.length_loopPow, Nat.add_mul, two_mul] at hl
      omega
    have hs := h.prefix
    rw [Path.loopPow_add, Path.loopPow_succ, Path.loopPow_one] at hs
    obtain ⟨r, hr, hf⟩ := ih _ hlt hs.suffix hqd hqi rfl
    rw [Path.loopPow_succ]
    exact ⟨r, hr, hf.trans (isInfix_comp_left _ _)⟩

end TauCeti.PathAlgebra
