/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Matrix.Reflection
import TauCeti.RepresentationTheory.SU2.RotationTorus

/-!
# Coordinate rotations in three dimensions

The matrices `rotationZ` and `rotationY` use the counterclockwise convention of Edmonds,
*Angular Momentum in Quantum Mechanics*, §1.3. We use `Matrix.specialOrthogonalGroup`
to express membership in `SO(3)`. The construction starts from
`TauCeti.SU2.rotationTorusHom` and uses `finRotate` to relate the two axes.
We record the zero-angle, angle-addition and transpose laws for both rotations,
the `2π` period of `rotationZ`, and the action of quarter turns on the standard basis vectors.
-/

public section

open Matrix

namespace TauCeti

/-- The counterclockwise rotation about the third coordinate axis through the angle `θ`. -/
noncomputable def rotationZ (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  SU2.rotationTorusHom (Circle.exp (-θ))

/-- The counterclockwise rotation about the second coordinate axis through the angle `θ`. -/
noncomputable def rotationY (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, 0, Real.sin θ; 0, 1, 0; -Real.sin θ, 0, Real.cos θ]

/-- The entries of `rotationZ θ` in the standard basis. -/
@[simp]
theorem rotationZ_apply (θ : ℝ) (i j : Fin 3) :
    rotationZ θ i j = !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1] i j := by
  rw [rotationZ, SU2.coe_rotationTorusHom]
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_neg, Real.sin_neg, neg_neg]

/-- The entries of `rotationY θ` in the standard basis. -/
@[simp]
theorem rotationY_apply (θ : ℝ) (i j : Fin 3) :
    rotationY θ i j = !![Real.cos θ, 0, Real.sin θ; 0, 1, 0; -Real.sin θ, 0, Real.cos θ] i j := by
  rw [rotationY]

/-- Relabelling the coordinate axes cyclically by `finRotate 3` turns `rotationZ θ`
into `rotationY θ`. -/
theorem rotationZ_submatrix_finRotate (θ : ℝ) :
    (rotationZ θ).submatrix (finRotate 3) (finRotate 3) = rotationY θ := by
  ext i j
  simp only [submatrix_apply, rotationZ_apply, rotationY_apply]
  fin_cases i <;> fin_cases j <;> rfl

/-- Composing rotations about the third axis adds their angles. -/
theorem rotationZ_mul (a b : ℝ) : rotationZ a * rotationZ b = rotationZ (a + b) := by
  rw [rotationZ, rotationZ, rotationZ]
  rw [neg_add, Circle.exp_add, map_mul, Submonoid.coe_mul]


/-- Composing rotations about the second axis adds their angles. -/
theorem rotationY_mul (a b : ℝ) : rotationY a * rotationY b = rotationY (a + b) := by
  simp only [← rotationZ_submatrix_finRotate, submatrix_mul_equiv, rotationZ_mul]

/-- The zero-angle rotation `rotationZ 0` is the identity matrix. -/
@[simp]
theorem rotationZ_zero : rotationZ 0 = 1 := by
  rw [rotationZ, neg_zero, Circle.exp_zero, map_one, Submonoid.coe_one]

/-- The zero-angle rotation `rotationY 0` is the identity matrix. -/
@[simp]
theorem rotationY_zero : rotationY 0 = 1 := by
  rw [← rotationZ_submatrix_finRotate, rotationZ_zero, submatrix_one_equiv]

/-- Transposing `rotationZ θ` reverses its angle. -/
@[simp]
theorem rotationZ_transpose (θ : ℝ) : (rotationZ θ)ᵀ = rotationZ (-θ) := by
  ext i j
  simp only [transpose_apply, rotationZ_apply, Real.cos_neg, Real.sin_neg, neg_neg]
  fin_cases i <;> fin_cases j <;> rfl

/-- Transposing `rotationY θ` reverses its angle. -/
@[simp]
theorem rotationY_transpose (θ : ℝ) : (rotationY θ)ᵀ = rotationY (-θ) := by
  rw [← rotationZ_submatrix_finRotate, transpose_submatrix, rotationZ_transpose,
    rotationZ_submatrix_finRotate]

/-- Adding a full turn to the angle leaves `rotationZ θ` unchanged. -/
@[simp]
theorem rotationZ_add_two_pi (θ : ℝ) : rotationZ (θ + 2 * Real.pi) = rotationZ θ := by
  ext i j
  simp only [rotationZ_apply, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The rotation `rotationZ θ` is special orthogonal. -/
@[simp]
theorem rotationZ_mem_specialOrthogonalGroup (θ : ℝ) :
    rotationZ θ ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [rotationZ]
  exact (SU2.rotationTorusHom (Circle.exp (-θ))).property

/-- The rotation `rotationY θ` is special orthogonal. -/
@[simp]
theorem rotationY_mem_specialOrthogonalGroup (θ : ℝ) :
    rotationY θ ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  have hZ : rotationZ θ * (rotationZ θ)ᵀ = 1 ∧ (rotationZ θ).det = 1 := by
    simpa only [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff] using
      rotationZ_mem_specialOrthogonalGroup θ
  rw [← rotationZ_submatrix_finRotate, mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  exact ⟨by rw [transpose_submatrix, submatrix_mul_equiv, hZ.1, submatrix_one_equiv],
    (det_submatrix_equiv_self (finRotate 3) _).trans hZ.2⟩

/-- The first column of a positive quarter turn about the third axis is `e₂`. -/
@[simp]
theorem rotationZ_pi_div_two_col_zero : (rotationZ (Real.pi / 2)).col 0 = Pi.single 1 1 := by
  funext i
  fin_cases i <;> simp [Matrix.col_apply]

/-- The third column of a positive quarter turn about the second axis is `e₁`. -/
@[simp]
theorem rotationY_pi_div_two_col_two : (rotationY (Real.pi / 2)).col 2 = Pi.single 0 1 := by
  funext i
  fin_cases i <;> simp [Matrix.col_apply]

end TauCeti
