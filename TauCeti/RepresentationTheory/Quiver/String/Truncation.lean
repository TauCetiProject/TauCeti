/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.String.Directed
public import TauCeti.RepresentationTheory.Quiver.Radical

/-!
# Strings in truncated path algebras

A directed word of positive length survives truncation precisely below the cutoff.
The empty word is a string for every cutoff.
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

end TauCeti.PathAlgebra
