/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.String.Truncation
public import TauCeti.RepresentationTheory.Quiver.OneLoop.Basic

/-!
# Strings in the cubic truncation of the one-loop quiver

On the one-loop quiver the cubic cutoff gives a string presentation in which checking
only pairs of adjacent letters misses a forbidden word.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver

universe w

variable (k : Type w) [CommSemiring k] [Nontrivial k]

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
