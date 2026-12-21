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
For admissible relations it suffices to check the square, both orientations
and primitivity. We retain the base point and traversal here.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver

universe u v w

section Semiring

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

theorem rotate (h : IsBand I p) (hr : p.IsRotation q) : IsBand I q :=
  ⟨h.primitive.rotate hr, IsString.loopPow_rotate h.powers hr⟩

theorem reverse (h : IsBand I p) : IsBand I p.reverse where
  primitive := h.primitive.reverse
  powers n := by simpa only [Path.reverse_loopPow] using (h.powers n).reverse

@[simp]
theorem reverse_iff : IsBand I p.reverse ↔ IsBand I p :=
  ⟨fun h => by simpa only [Path.reverse_reverse] using h.reverse, reverse⟩

end IsBand

/-- The square test for band words. The empty word fails the primitivity test. -/
theorem isBand_iff_of_exists_ofPath_mem
    (hI : ∃ N, ∀ x : Quiver.TotalPath Q, N ≤ x.2.2.length → ofPath x ∈ I) :
    IsBand I p ↔ p.IsPrimitiveLoop ∧ IsString I (p.comp p) ∧
      (¬ ∃ q : Path (V := Q) a a, Symmetrify.of.mapPath q = p) ∧
      (¬ ∃ q : Path (V := Q) a a, (Symmetrify.of.mapPath q).reverse = p) :=
  ⟨fun h => ⟨h.primitive,
    (isString_loopPow_iff_of_exists_ofPath_mem hI h.length_ne_zero).mp h.powers⟩,
    fun ⟨hp, hs, hd, hi⟩ => ⟨hp, hs.loopPow_of_square hd hi⟩⟩

end Semiring

variable {k : Type w} [CommSemiring k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] {a : Symmetrify Q} {p : Path a a}

/-- The square test for band words. The empty word fails the primitivity test. -/
theorem isBand_iff (hI : IsAdmissibleIdeal I) :
    IsBand I p ↔ p.IsPrimitiveLoop ∧ IsString I (p.comp p) ∧
      (¬ ∃ q : Path (V := Q) a a, Symmetrify.of.mapPath q = p) ∧
      (¬ ∃ q : Path (V := Q) a a, (Symmetrify.of.mapPath q).reverse = p) :=
  isBand_iff_of_exists_ofPath_mem hI.exists_ofPath_mem

end TauCeti.PathAlgebra
