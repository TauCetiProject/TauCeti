/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.LinearAlgebra.Matrix.Ideal
import TauCeti.LinearAlgebra.Matrix.IdealEntries

/-!
# The Jacobson radical of a matrix ring

A matrix over a ring, not necessarily commutative, lies in the Jacobson radical of the ring of
square matrices when its entries lie in the radical of the coefficients; this is Mathlib's
`Ideal.matrix_jacobson_le`. So a ring homomorphism whose kernel lies in the radical induces a
homomorphism of matrix rings with the same property.

## Main results

* `RingHom.ker_mapMatrix_le_jacobson`: if the kernel of `f` lies in the Jacobson radical, then so
  does the kernel of `f` applied to the entries of square matrices.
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
  refine Ideal.matrix_jacobson_le _ fun i j ↦ ?_
  rw [Ideal.jacobson_bot]
  exact hf (Matrix.forall_mem_ker_iff_map_eq_zero.mpr (by simpa using hM) i j)
