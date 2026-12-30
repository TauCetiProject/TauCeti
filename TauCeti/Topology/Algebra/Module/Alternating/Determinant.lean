/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# The determinant as a continuous alternating map

Over a commutative topological ring the determinant is a continuous alternating map of the rows of a
matrix. This is the continuous version of Mathlib's `Matrix.detRowAlternating`.

## Main definitions

* `Matrix.detRowContinuousAlternating`: the determinant as a continuous alternating map.

## Main results

* `Matrix.coe_detRowContinuousAlternating`, `Matrix.detRowContinuousAlternating_comp_of_symm`: as a
  function it is `Matrix.det` up to the identification `Matrix.of` of families of rows with
  matrices.
-/

public section

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R]

/-- The determinant over a commutative topological ring, as a continuous alternating map of the rows
of the matrix. -/
def detRowContinuousAlternating : (n → R) [⋀^n]→L[R] R where
  __ := detRowAlternating
  -- `detRowAlternating` takes `v` to `det (of v)`, and `of` is the identity on functions.
  cont := (continuous_matrix fun i j ↦ continuous_apply_apply i j :
    Continuous (of : (n → n → R) → Matrix n n R)).matrix_det

/-- The value of `detRowContinuousAlternating` is the determinant of the matrix with the given
rows. -/
@[simp]
theorem detRowContinuousAlternating_apply (v : n → n → R) :
    detRowContinuousAlternating v = det v := (rfl)

/-- As a function of the rows, `detRowContinuousAlternating` is `Matrix.det` after the
identification `Matrix.of` of families of rows with matrices. -/
theorem coe_detRowContinuousAlternating :
    ⇑(detRowContinuousAlternating : (n → R) [⋀^n]→L[R] R) = det ∘ of :=
  -- `Matrix.of` is the identity on the underlying functions, so both sides are `det v` at `v`.
  funext detRowContinuousAlternating_apply

/-- The determinant of a matrix is `detRowContinuousAlternating` of its family of rows. -/
theorem detRowContinuousAlternating_comp_of_symm :
    ⇑(detRowContinuousAlternating : (n → R) [⋀^n]→L[R] R) ∘ of.symm = det := by
  rw [coe_detRowContinuousAlternating, Function.comp_assoc, of.self_comp_symm, Function.comp_id]

end Matrix
