/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Antitranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Reversal
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# The antitranspose as a homeomorphism of `GLₘ(R)`

The antitranspose of a square matrix is its reflection in the antidiagonal
(`Matrix.antitranspose`). It reverses products, so it preserves invertibility, and over a
commutative ring with a topology it is a homeomorphism from `GLₘ(R)` to itself. It is an
involution, and on the upper-unitriangular group it is the inverse followed by the reversal
`TauCeti.UpperUnitriangularGroup.reversal`.

## Main definitions

* `Matrix.GeneralLinearGroup.antitransposeHomeomorph`: the antitranspose as a homeomorphism of
  `GLₘ(R)`.

## Main results

* `Matrix.GeneralLinearGroup.antitransposeHomeomorph_mul`: it reverses products.
* `Matrix.GeneralLinearGroup.antitransposeHomeomorph_inv`: it commutes with inversion.
* `Matrix.GeneralLinearGroup.antitransposeHomeomorph_coe_upperUnitriangularGroup`: its values on the
  upper-unitriangular group.
-/

public section

open Matrix Matrix.GeneralLinearGroup TauCeti TauCeti.UpperUnitriangularGroup

namespace Matrix.GeneralLinearGroup

variable {R : Type*} [CommRing R] [TopologicalSpace R] {m : ℕ}

variable (R m) in
/-- The antitranspose, the reflection of a matrix in the antidiagonal, as a homeomorphism of
`GLₘ(R)`. -/
def antitransposeHomeomorph : GL (Fin m) R ≃ₜ GL (Fin m) R :=
  ((transposeContinuousMulEquiv (Fin m)).toHomeomorph.trans MulOpposite.opHomeomorph.symm).trans
    (reindexContinuousMulEquiv R Fin.revPerm).toHomeomorph

/-- The matrix of `antitransposeHomeomorph R m g` is the antitranspose of the matrix of `g`. -/
@[simp]
theorem coe_antitransposeHomeomorph (g : GL (Fin m) R) :
    (antitransposeHomeomorph R m g : Matrix (Fin m) (Fin m) R) =
      (g : Matrix (Fin m) (Fin m) R).antitranspose := by
  ext i j
  simp [antitransposeHomeomorph]

/-- The antitranspose is an involution. -/
@[simp]
theorem antitransposeHomeomorph_antitransposeHomeomorph (g : GL (Fin m) R) :
    antitransposeHomeomorph R m (antitransposeHomeomorph R m g) = g :=
  Units.ext (by simp)

/-- The antitranspose is its own inverse homeomorphism. -/
@[simp]
theorem antitransposeHomeomorph_symm :
    (antitransposeHomeomorph R m).symm = antitransposeHomeomorph R m :=
  Homeomorph.ext fun g ↦ by
    rw [Homeomorph.symm_apply_eq, antitransposeHomeomorph_antitransposeHomeomorph]

/-- The antitranspose reverses products. -/
theorem antitransposeHomeomorph_mul (g h : GL (Fin m) R) :
    antitransposeHomeomorph R m (g * h) =
      antitransposeHomeomorph R m h * antitransposeHomeomorph R m g :=
  Units.ext (by simp [antitranspose_mul])

/-- The antitranspose fixes the identity. -/
@[simp]
theorem antitransposeHomeomorph_one : antitransposeHomeomorph R m 1 = 1 :=
  Units.ext (by simp)

/-- The antitranspose commutes with inversion. -/
@[simp]
theorem antitransposeHomeomorph_inv (g : GL (Fin m) R) :
    antitransposeHomeomorph R m g⁻¹ = (antitransposeHomeomorph R m g)⁻¹ :=
  eq_inv_of_mul_eq_one_right <| by
    rw [← antitransposeHomeomorph_mul, inv_mul_cancel, antitransposeHomeomorph_one]

/-- On an upper-unitriangular matrix `u` the antitranspose is the reversal of `u⁻¹`. -/
theorem antitransposeHomeomorph_coe_upperUnitriangularGroup
    (u : upperUnitriangularGroup (Fin m) R) :
    antitransposeHomeomorph R m u = UpperUnitriangularGroup.reversal R m u⁻¹ :=
  Units.ext (by rw [UpperUnitriangularGroup.coe_reversal_eq_antitranspose]; simp)

end Matrix.GeneralLinearGroup
