/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix

/-!
# Continuity of matrix-vector products on a set

The relative version of Mathlib's `Continuous.matrix_mulVec`: if a matrix field `A` and a vector
field `v` are continuous on a set `s`, then so is `x ↦ A x *ᵥ v x`. This is how the coefficient
terms `Aⁱ wᵢ` and `B u` of a linear system of partial differential equations inherit continuity on
a closed time slab.
-/

public section

open Matrix

/-- If `A` and `v` are continuous on `s`, then so is the matrix-vector product
`x ↦ A x *ᵥ v x`. -/
theorem ContinuousOn.matrix_mulVec {X R m n : Type*} [TopologicalSpace X] [TopologicalSpace R]
    [NonUnitalNonAssocSemiring R] [ContinuousAdd R] [ContinuousMul R] [Fintype n]
    {A : X → Matrix m n R} {v : X → n → R} {s : Set X} (hA : ContinuousOn A s)
    (hv : ContinuousOn v s) : ContinuousOn (fun x ↦ A x *ᵥ v x) s :=
  (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn (hA.prodMk hv)
