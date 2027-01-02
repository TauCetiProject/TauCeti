/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.LinearAlgebra.Matrix.Ideal
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.LinearAlgebra.Matrix.IdealEntries
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Local homomorphisms and matrices over noncommutative rings

A surjective local homomorphism of rings, not necessarily commutative, stays local when it is
applied entrywise to square matrices: a square matrix is a unit as soon as its image is. For a
local homomorphism of commutative rings surjectivity is not needed, see
`Matrix.isLocalHom_mapMatrix`.

## Main results

* `RingHom.ker_mapMatrix_le_jacobson`: when the kernel of a ring homomorphism lies in the Jacobson
  radical, so does the kernel of the induced homomorphism of square matrices.
* `RingHom.isLocalHom_mapMatrix_of_surjective`: a surjective local homomorphism of rings is local
  on square matrices.
-/

public section

/-- **Matrices over a kernel in the radical.** If the kernel of a homomorphism of rings, not
necessarily commutative, lies in the Jacobson radical, then so does the kernel of the induced
homomorphism of square matrices. -/
theorem RingHom.ker_mapMatrix_le_jacobson {n R S : Type*} [Fintype n] [DecidableEq n]
    [Ring R] [Semiring S] {f : R →+* S} (hf : RingHom.ker f ≤ Ring.jacobson R) :
    RingHom.ker (f.mapMatrix : Matrix n n R →+* Matrix n n S) ≤ Ring.jacobson (Matrix n n R) := by
  intro M hM
  rw [← Ideal.jacobson_bot, ← Ideal.matrix_bot n]
  refine Ideal.matrix_jacobson_le _ fun i j => ?_
  rw [Ideal.jacobson_bot]
  exact hf (Matrix.forall_mem_ker_iff_map_eq_zero.mpr (by simpa using hM) i j)

/-- A surjective local homomorphism of rings, not necessarily commutative, is local on square
matrices. For commutative rings `Matrix.isLocalHom_mapMatrix` does not need surjectivity. -/
theorem RingHom.isLocalHom_mapMatrix_of_surjective {n R S : Type*} [Fintype n] [DecidableEq n]
    [Ring R] [Ring S] (f : R →+* S) [IsLocalHom f] (hf : Function.Surjective f) :
    IsLocalHom (f.mapMatrix : Matrix n n R →+* Matrix n n S) :=
  TauCeti.Ring.isLocalHom_of_ker_le_jacobson (Matrix.map_surjective hf)
    (RingHom.ker_mapMatrix_le_jacobson (TauCeti.Ring.ker_le_jacobson_of_isLocalHom f))
