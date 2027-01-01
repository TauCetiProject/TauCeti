/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Algebra.Algebra.Units.Real
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Scalar
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Scaling an invertible real matrix to determinant `±1`

Every invertible real matrix `y` of size `n` can be scaled by a positive real number to a matrix of
determinant `±1`, by `|det y| ^ (-1 / n)`. The corresponding scalar matrix depends continuously on
`y`. It is the only positive scalar matrix with this property, because the identity is the only
positive scalar matrix of determinant `±1`.

## Main definitions

* `Matrix.GeneralLinearGroup.detScalar y`: the scalar matrix `|det y| ^ (-1 / n)`.

## Main results

* `Matrix.GeneralLinearGroup.detScalar_mem_posRealSubgroup`,
  `Matrix.GeneralLinearGroup.abs_det_detScalar_mul`: `detScalar y` is a positive scalar matrix, and
  `detScalar y * y` has determinant `±1`.
* `Matrix.GeneralLinearGroup.detScalar_eq_of_mem_posRealSubgroup`: it is the only positive scalar
  matrix with this property.
* `Matrix.GeneralLinearGroup.continuous_detScalar`: `detScalar y` is continuous in `y`.
* `Matrix.GeneralLinearGroup.eq_one_of_mem_posRealSubgroup_of_abs_det_eq_one`: a positive scalar
  matrix of determinant `±1` is the identity.
-/

public section

noncomputable section

namespace Matrix.GeneralLinearGroup

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- A positive real scalar matrix of determinant `±1` is the identity. -/
theorem eq_one_of_mem_posRealSubgroup_of_abs_det_eq_one {z : GL m ℝ}
    (hz : z ∈ Units.posRealSubgroup (Matrix m m ℝ)) (h : |(z : Matrix m m ℝ).det| = 1) : z = 1 := by
  cases isEmpty_or_nonempty m
  · exact Subsingleton.elim _ _
  obtain ⟨r, hr, hrz⟩ := Units.mem_posRealSubgroup_iff_exists_algebraMap_eq.1 hz
  rw [← hrz, Algebra.algebraMap_eq_smul_one, det_smul, det_one, mul_one, abs_of_pos (by positivity),
    pow_eq_one_iff_of_nonneg hr.le Fintype.card_ne_zero] at h
  exact Units.ext (by rw [← hrz, h, map_one, Units.val_one])

private theorem abs_det_pos (y : GL m ℝ) : 0 < |(y : Matrix m m ℝ).det| :=
  abs_pos.2 (det y).ne_zero

/-- The positive scalar matrix `|det y| ^ (-1 / n)`, for `n` the size of `y`, which scales the
determinant of `y` to `±1`. -/
def detScalar (y : GL m ℝ) : GL m ℝ :=
  scalar m (.mk0 (|(y : Matrix m m ℝ).det| ^ (-(Fintype.card m : ℝ)⁻¹))
    (Real.rpow_pos_of_pos (abs_det_pos y) _).ne')

@[simp]
theorem coe_detScalar (y : GL m ℝ) : (detScalar y : Matrix m m ℝ) =
    Matrix.scalar m (|(y : Matrix m m ℝ).det| ^ (-(Fintype.card m : ℝ)⁻¹)) :=
  (rfl)

/-- The scalar matrix `detScalar y` depends continuously on `y`. -/
@[continuity, fun_prop]
theorem continuous_detScalar : Continuous (detScalar (m := m)) := by
  refine continuous_scalar.comp (Units.isEmbedding_val₀.continuous_iff.2 ?_)
  exact (Units.continuous_val.matrix_det.abs).rpow_const fun y ↦ .inl (abs_det_pos y).ne'

theorem detScalar_mem_posRealSubgroup (y : GL m ℝ) :
    detScalar y ∈ Units.posRealSubgroup (Matrix m m ℝ) :=
  Units.mem_posRealSubgroup_iff_exists_algebraMap_eq.2
    ⟨_, Real.rpow_pos_of_pos (abs_det_pos y) _, (coe_detScalar y).symm⟩

/-- The determinant of `detScalar y` is `|det y|⁻¹`, for matrices of positive size. -/
theorem det_detScalar [Nonempty m] (y : GL m ℝ) :
    (detScalar y : Matrix m m ℝ).det = |(y : Matrix m m ℝ).det|⁻¹ := by
  have hn : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [coe_detScalar, Matrix.scalar_apply, det_diagonal, Finset.prod_const, Finset.card_univ,
    ← Real.rpow_natCast, ← Real.rpow_mul (abs_det_pos y).le, neg_mul, inv_mul_cancel₀ hn,
    Real.rpow_neg_one]

/-- The matrix `detScalar y * y` has determinant `±1`. -/
theorem abs_det_detScalar_mul (y : GL m ℝ) :
    |((detScalar y * y : GL m ℝ) : Matrix m m ℝ).det| = 1 := by
  cases isEmpty_or_nonempty m
  · simp
  rw [Units.val_mul, det_mul, det_detScalar, abs_mul, abs_inv, abs_abs,
    inv_mul_cancel₀ (abs_det_pos y).ne']

/-- **Uniqueness of the scaling.** A positive scalar matrix `z` for which `z * y` has determinant
`±1` is equal to `detScalar y`. -/
theorem detScalar_eq_of_mem_posRealSubgroup {y z : GL m ℝ}
    (hz : z ∈ Units.posRealSubgroup (Matrix m m ℝ))
    (h : |((z * y : GL m ℝ) : Matrix m m ℝ).det| = 1) : detScalar y = z := by
  refine (mul_inv_eq_one.1 (eq_one_of_mem_posRealSubgroup_of_abs_det_eq_one
    (mul_mem hz (inv_mem (detScalar_mem_posRealSubgroup y))) ?_)).symm
  have h' := abs_det_detScalar_mul y
  rw [Units.val_mul, det_mul, abs_mul] at h h'
  rw [Units.val_mul, det_mul, abs_mul, Matrix.coe_units_inv, det_nonsing_inv, Ring.inverse_eq_inv',
    abs_inv, mul_right_cancel₀ (abs_det_pos y).ne' (h.trans h'.symm)]
  exact mul_inv_cancel₀ (abs_det_pos _).ne'

end Matrix.GeneralLinearGroup
