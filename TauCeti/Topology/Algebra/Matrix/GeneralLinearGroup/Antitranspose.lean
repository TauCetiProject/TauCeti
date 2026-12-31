/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Antitranspose
public import Mathlib.Topology.Instances.Matrix

/-!
# The antitranspose as a homeomorphism of `GLₘ(R)`

Over a commutative semiring with a topology, the antitranspose of invertible matrices
(`Matrix.GeneralLinearGroup.antitranspose`), the reflection in the antidiagonal, is a homeomorphism
from `GLₘ(R)` to itself.

## Main definitions

* `Matrix.GeneralLinearGroup.antitransposeHomeomorph`: the antitranspose as a homeomorphism of
  `GLₘ(R)`.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {R : Type*} [CommSemiring R] [TopologicalSpace R] {m : ℕ}

/-- The antitranspose is continuous on `GLₘ(R)`. -/
theorem continuous_antitranspose : Continuous (antitranspose : GL (Fin m) R → GL (Fin m) R) := by
  have h : Continuous (Matrix.antitranspose : Matrix (Fin m) (Fin m) R → _) :=
    continuous_matrix fun i j ↦ by
      simpa only [Matrix.antitranspose_apply, id] using continuous_id.matrix_elem j.rev i.rev
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · simpa only [Function.comp_def, coe_antitranspose] using h.comp Units.continuous_val
  · simpa only [Function.comp_def, ← antitranspose_inv, coe_antitranspose] using
      h.comp Units.continuous_coe_inv

variable (R m) in
/-- The antitranspose, the reflection of a matrix in the antidiagonal, as a homeomorphism of
`GLₘ(R)`. -/
def antitransposeHomeomorph : GL (Fin m) R ≃ₜ GL (Fin m) R where
  toFun := antitranspose
  invFun := antitranspose
  left_inv := antitranspose_antitranspose
  right_inv := antitranspose_antitranspose
  continuous_toFun := continuous_antitranspose
  continuous_invFun := continuous_antitranspose

/-- As a map, `antitransposeHomeomorph R m` is `Matrix.GeneralLinearGroup.antitranspose`. -/
@[simp]
theorem antitransposeHomeomorph_apply (g : GL (Fin m) R) :
    antitransposeHomeomorph R m g = antitranspose g :=
  (rfl)

/-- The antitranspose is its own inverse homeomorphism. -/
@[simp]
theorem antitransposeHomeomorph_symm :
    (antitransposeHomeomorph R m).symm = antitransposeHomeomorph R m :=
  Homeomorph.ext fun g ↦ by simp [Homeomorph.symm_apply_eq]

end Matrix.GeneralLinearGroup
