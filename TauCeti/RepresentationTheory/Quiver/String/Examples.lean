/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.String.Directed
public import TauCeti.RepresentationTheory.Quiver.Radical
public import TauCeti.RepresentationTheory.Quiver.OneLoop.Basic

/-!
# Strings in truncated path algebras

A directed word of positive length survives truncation precisely below the cutoff.
On the one-loop quiver the cubic cutoff gives a string presentation in which checking
only pairs of adjacent letters misses a forbidden word.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver

universe u v w

variable (k : Type w) [CommSemiring k] [Nontrivial k]

/-- At every truncation, including the unit ideal, the empty word remains a string.
For all other directed words the cutoff is strict. -/
theorem isString_mapPath_arrowIdeal_pow_iff {Q : Type u} [Quiver.{v} Q] [Finite Q]
    {a b : Q} (p : Path a b) (n : ℕ) :
    IsString (arrowIdeal k Q ^ n) (Symmetrify.of.mapPath p) ↔
      p.length = 0 ∨ p.length < n := by
  cases p with
  | nil => simp
  | cons p e =>
    have hp : (p.cons e).length ≠ 0 := by simp
    rw [isString_mapPath_iff _ _ hp, ofPath_mem_arrowIdeal_pow_iff, not_le, or_iff_right hp]

open TauCeti.Quiver (OneLoop)
open TauCeti.Quiver.OneLoop (loop)

/-- In the cubic truncation the square of the loop is a string, but the cube is not,
even though both its length-two factors are that square. -/
theorem isString_sq_and_not_isString_cube_oneLoop :
    IsString (arrowIdeal k OneLoop ^ 3) (Symmetrify.of.mapPath (loop.toPath.cons loop)) ∧
    ¬ IsString (arrowIdeal k OneLoop ^ 3)
      (Symmetrify.of.mapPath ((loop.toPath.cons loop).cons loop)) := by
  rw [isString_mapPath_arrowIdeal_pow_iff, isString_mapPath_arrowIdeal_pow_iff]
  simp

end TauCeti.PathAlgebra
