/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix

/-!
# The transpose of matrices, topologically

For the entrywise product topologies, `Matrix.transpose` is continuous in both directions, so it is
a homeomorphism `Matrix m n R ≃ₜ Matrix n m R`.

## Main definitions

* `Matrix.transposeHomeomorph`: `Matrix.transpose` as a homeomorphism.
-/

public section

namespace Matrix

variable (m n R : Type*) [TopologicalSpace R]

/-- `Matrix.transpose` as a homeomorphism `Matrix m n R ≃ₜ Matrix n m R`, for the entrywise
product topologies. -/
def transposeHomeomorph : Matrix m n R ≃ₜ Matrix n m R where
  toFun := transpose
  invFun := transpose
  left_inv := transpose_transpose
  right_inv := transpose_transpose
  continuous_toFun := continuous_id.matrix_transpose
  continuous_invFun := continuous_id.matrix_transpose

/-- The inverse of `Matrix.transposeHomeomorph` is again the transpose. -/
@[simp]
theorem transposeHomeomorph_symm :
    (transposeHomeomorph m n R).symm = transposeHomeomorph n m R :=
  (rfl)

variable {m n R}

/-- `Matrix.transposeHomeomorph` is the transpose. -/
@[simp]
theorem transposeHomeomorph_apply (A : Matrix m n R) : transposeHomeomorph m n R A = Aᵀ :=
  (rfl)

end Matrix
