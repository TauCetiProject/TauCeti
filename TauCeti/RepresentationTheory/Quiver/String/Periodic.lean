/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Quiver.Path.Rotation
public import TauCeti.RepresentationTheory.Quiver.String.Concatenation
public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Basic
import TauCeti.Combinatorics.Quiver.Prefunctor

/-!
# Periodic strings

A closed word using both orientations has all powers strings as soon as its square
is a string. Conversely, if the ideal contains all sufficiently long paths, every
nonempty periodic string uses both orientations. This applies to admissible ideals.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver

universe u v w

section Semiring

variable {k : Type w} [Semiring k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  {I : Ideal (pathAlgebra k Q)} {a b : Symmetrify Q} {p : Path a a} {q : Path b b}

/-- The periodic string condition is independent of the chosen cut. -/
theorem IsString.loopPow_rotate (h : ∀ n, IsString I (p.loopPow n))
    (hr : p.IsRotation q) (n : ℕ) : IsString I (q.loopPow n) := by
  obtain ⟨x, y, rfl, rfl⟩ := Path.IsRotation.isRotation_iff.mp hr
  have hs := h (n + 1)
  rw [Path.loopPow_rotate_succ] at hs
  exact hs.suffix.prefix

namespace IsString

/-- For a closed word using both orientations, testing its square suffices
to show that every power is a string. No admissibility assumption is needed. -/
theorem loopPow_of_square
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

/-- A nonempty periodic string cannot consist entirely of direct letters. -/
theorem not_direct_of_loopPow_of_exists_ofPath_mem
    {a : Q} {p : Path (Symmetrify.of.obj a) (Symmetrify.of.obj a)}
    (hI : ∃ N, ∀ x : Quiver.TotalPath Q, N ≤ x.2.2.length → ofPath x ∈ I)
    (hp : p.length ≠ 0)
    (h : ∀ n, IsString I (p.loopPow n)) :
    ¬ ∃ q : Path a a, Symmetrify.of.mapPath q = p := by
  rintro ⟨q, rfl⟩
  rw [Prefunctor.length_mapPath] at hp
  obtain ⟨N, hN⟩ := hI
  have hlen : N + 1 ≤ (q.loopPow (N + 1)).length := by
    rw [Path.length_loopPow]
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hp)
  refine (h (N + 1)).direct (q.loopPow (N + 1)) (by omega) ?_ (hN _ ((Nat.le_succ N).trans hlen))
  rw [Prefunctor.mapPath_loopPow Symmetrify.of q]

/-- A nonempty periodic string cannot consist entirely of inverse letters. -/
theorem not_inverse_of_loopPow_of_exists_ofPath_mem
    {a : Q} {p : Path (Symmetrify.of.obj a) (Symmetrify.of.obj a)}
    (hI : ∃ N, ∀ x : Quiver.TotalPath Q, N ≤ x.2.2.length → ofPath x ∈ I)
    (hp : p.length ≠ 0)
    (h : ∀ n, IsString I (p.loopPow n)) :
    ¬ ∃ q : Path a a, (Symmetrify.of.mapPath q).reverse = p := by
  have hr : ∀ n, IsString I (p.reverse.loopPow n) := fun n => by
    simpa only [Path.reverse_loopPow] using (h n).reverse
  rintro ⟨q, hq⟩
  apply not_direct_of_loopPow_of_exists_ofPath_mem hI
    (by simpa only [Path.length_reverse] using hp) hr
  exact ⟨q, by rw [← hq, Path.reverse_reverse]⟩

end IsString

/-- For a nonempty closed word, all powers are strings precisely when the square
is a string and the word is neither wholly direct nor wholly inverse. -/
theorem isString_loopPow_iff_of_exists_ofPath_mem
    (hI : ∃ N, ∀ x : Quiver.TotalPath Q, N ≤ x.2.2.length → ofPath x ∈ I)
    (hp : p.length ≠ 0) :
    (∀ n, IsString I (p.loopPow n)) ↔ IsString I (p.comp p) ∧
      (¬ ∃ q : Path (V := Q) a a, Symmetrify.of.mapPath q = p) ∧
      (¬ ∃ q : Path (V := Q) a a, (Symmetrify.of.mapPath q).reverse = p) := by
  refine ⟨fun h => ⟨?_, IsString.not_direct_of_loopPow_of_exists_ofPath_mem hI hp h,
    IsString.not_inverse_of_loopPow_of_exists_ofPath_mem hI hp h⟩,
    fun ⟨hs, hd, hi⟩ => hs.loopPow_of_square hd hi⟩
  have hs := h (1 + 1)
  rw [Path.loopPow_succ, Path.loopPow_one] at hs
  exact hs

end Semiring

variable {k : Type w} [CommSemiring k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] {a : Symmetrify Q} {p : Path a a}

namespace IsString

/-- A nonempty periodic string cannot consist entirely of direct letters. -/
theorem not_direct_of_loopPow (hI : IsAdmissibleIdeal I) (hp : p.length ≠ 0)
    (h : ∀ n, IsString I (p.loopPow n)) :
    ¬ ∃ q : Path (V := Q) a a, Symmetrify.of.mapPath q = p :=
  not_direct_of_loopPow_of_exists_ofPath_mem hI.exists_ofPath_mem hp h

/-- A nonempty periodic string cannot consist entirely of inverse letters. -/
theorem not_inverse_of_loopPow (hI : IsAdmissibleIdeal I) (hp : p.length ≠ 0)
    (h : ∀ n, IsString I (p.loopPow n)) :
    ¬ ∃ q : Path (V := Q) a a, (Symmetrify.of.mapPath q).reverse = p :=
  not_inverse_of_loopPow_of_exists_ofPath_mem hI.exists_ofPath_mem hp h

end IsString

/-- For a nonempty closed word, all powers are strings precisely when the square
is a string and the word is neither wholly direct nor wholly inverse. -/
theorem isString_loopPow_iff (hI : IsAdmissibleIdeal I) (hp : p.length ≠ 0) :
    (∀ n, IsString I (p.loopPow n)) ↔ IsString I (p.comp p) ∧
      (¬ ∃ q : Path (V := Q) a a, Symmetrify.of.mapPath q = p) ∧
      (¬ ∃ q : Path (V := Q) a a, (Symmetrify.of.mapPath q).reverse = p) :=
  isString_loopPow_iff_of_exists_ofPath_mem hI.exists_ofPath_mem hp

end TauCeti.PathAlgebra
