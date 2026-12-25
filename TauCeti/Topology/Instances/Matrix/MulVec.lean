/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Matrix

/-!
# Series of matrices applied to a vector

A convergent series of matrices can be applied to a vector term by term: if `∑ F t = M`, then
`∑ F t *ᵥ v = M *ᵥ v` (`HasSum.matrix_mulVec`). The rows may be indexed by any type, and the sum
may be taken along any summation filter.
-/

public section

open scoped Matrix

variable {ι m n R : Type*} [Fintype n] [NonUnitalNonAssocSemiring R] [TopologicalSpace R]
  [IsTopologicalSemiring R] {L : SummationFilter ι}

/-- A convergent series of matrices can be applied to a vector term by term. -/
theorem HasSum.matrix_mulVec {F : ι → Matrix m n R} {M : Matrix m n R} (h : HasSum F M L)
    (v : n → R) : HasSum (fun t ↦ F t *ᵥ v) (M *ᵥ v) L :=
  h.map (Matrix.mulVec.addMonoidHomLeft v) (continuous_id.matrix_mulVec continuous_const)
