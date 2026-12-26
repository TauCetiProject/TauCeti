/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Ideal
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Local homomorphisms and matrices over noncommutative rings

A surjective local homomorphism of rings, not necessarily commutative, stays local when it is
applied entrywise to square matrices: a square matrix is a unit as soon as its image is. For a
local homomorphism of commutative rings surjectivity is not needed, see
`Matrix.isLocalHom_mapMatrix`.

## Main results

* `RingHom.isLocalHom_mapMatrix_of_surjective`: the statement above.
-/

public section

/-- A surjective local homomorphism of rings, not necessarily commutative, is local on square
matrices. For commutative rings `Matrix.isLocalHom_mapMatrix` does not need surjectivity. -/
theorem RingHom.isLocalHom_mapMatrix_of_surjective {n R S : Type*} [Fintype n] [DecidableEq n]
    [Ring R] [Ring S] (f : R →+* S) [IsLocalHom f] (hf : Function.Surjective f) :
    IsLocalHom (f.mapMatrix : Matrix n n R →+* Matrix n n S) := by
  refine TauCeti.Ring.isLocalHom_of_ker_le_jacobson (Matrix.map_surjective hf) fun M hM => ?_
  have hM' (i j : n) : f (M i j) = 0 := by
    simpa using Matrix.ext_iff.mpr (RingHom.mem_ker.mp hM) i j
  rw [← Ideal.jacobson_bot, ← Ideal.matrix_bot n]
  refine Ideal.matrix_jacobson_le _ fun i j => ?_
  rw [Ideal.jacobson_bot]
  exact TauCeti.Ring.ker_le_jacobson_of_isLocalHom f (RingHom.mem_ker.mpr (hM' i j))
