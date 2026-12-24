/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix

/-!
# Continuity on a set of dot products and matrix-vector products

The `ContinuousOn` counterparts of Mathlib's `Continuous.dotProduct` and `Continuous.matrix_mulVec`:
the dot product of two vector-valued functions continuous on a set, and the product of a
matrix-valued and a vector-valued function continuous on a set, are continuous there.
The counterpart of `Continuous.matrix_mul` is `ContinuousOn.matrix_mul` in
`TauCeti.Topology.Instances.Matrix`.
-/

public section

open Matrix

variable {X m n R : Type*} [TopologicalSpace X] [TopologicalSpace R] [Fintype n]
  {s : Set X}

/-- The dot product of two vector-valued functions continuous on a set is continuous there. -/
@[fun_prop]
protected theorem ContinuousOn.dotProduct [Mul R] [AddCommMonoid R] [ContinuousAdd R]
    [ContinuousMul R] {v w : X → n → R} (hv : ContinuousOn v s) (hw : ContinuousOn w s) :
    ContinuousOn (fun x ↦ v x ⬝ᵥ w x) s :=
  continuousOn_iff_continuous_domRestrict.2 (hv.domRestrict.dotProduct hw.domRestrict)

/-- The product of a matrix-valued function and a vector-valued function continuous on a set is
continuous there. -/
@[fun_prop]
theorem ContinuousOn.matrix_mulVec [NonUnitalNonAssocSemiring R] [ContinuousAdd R]
    [ContinuousMul R] {A : X → Matrix m n R} {v : X → n → R}
    (hA : ContinuousOn A s) (hv : ContinuousOn v s) : ContinuousOn (fun x ↦ A x *ᵥ v x) s :=
  continuousOn_iff_continuous_domRestrict.2 (hA.domRestrict.matrix_mulVec hv.domRestrict)
