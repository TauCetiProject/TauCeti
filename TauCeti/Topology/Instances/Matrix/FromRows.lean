/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Topology.Instances.Matrix

/-!
# Continuity of stacking the rows of two matrices

`Continuous.matrix_fromRows` is the version of Mathlib's `Continuous.matrix_fromBlocks` for
`Matrix.fromRows`, the matrix with the rows of one matrix followed by the rows of another.
-/

public section

/-- Stacking the rows of two continuous families of matrices is continuous. -/
@[continuity, fun_prop]
theorem Continuous.matrix_fromRows {X R m₁ m₂ n : Type*} [TopologicalSpace X] [TopologicalSpace R]
    {A : X → Matrix m₁ n R} {B : X → Matrix m₂ n R} (hA : Continuous A) (hB : Continuous B) :
    Continuous fun x ↦ Matrix.fromRows (A x) (B x) :=
  continuous_matrix <| by
    rintro (i | i) j
    · simpa using hA.matrix_elem i j
    · simpa using hB.matrix_elem i j
