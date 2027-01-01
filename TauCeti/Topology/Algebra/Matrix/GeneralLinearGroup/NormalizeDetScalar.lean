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

* `Matrix.GeneralLinearGroup.normalizeDetScalar`: the homomorphism that sends `y` to the scalar
  matrix `|det y| ^ (-1 / n)`.

## Main results

* `Matrix.GeneralLinearGroup.normalizeDetScalar_mem_posRealSubgroup`,
  `Matrix.GeneralLinearGroup.abs_det_normalizeDetScalar_mul`: `normalizeDetScalar y` is a positive
  scalar matrix, and `normalizeDetScalar y * y` has determinant `±1`.
* `Matrix.GeneralLinearGroup.normalizeDetScalar_eq_of_mem_posRealSubgroup`: it is the only positive
  scalar matrix with this property.
* `Matrix.GeneralLinearGroup.continuous_normalizeDetScalar`: `normalizeDetScalar y` is continuous in
  `y`.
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
  have hdet : (z : Matrix m m ℝ).det = r ^ Fintype.card m := by
    simp [← hrz, Algebra.algebraMap_eq_smul_one]
  rw [hdet, abs_of_pos (pow_pos hr _), pow_eq_one_iff_of_nonneg hr.le Fintype.card_ne_zero] at h
  exact Units.ext (by rw [← hrz, h, map_one, Units.val_one])

private theorem abs_det_pos (y : GL m ℝ) : 0 < |(y : Matrix m m ℝ).det| :=
  abs_pos.2 (det y).ne_zero

/-- The homomorphism that sends `y` to the positive scalar matrix `|det y| ^ (-1 / n)`, for `n` the
size of `y`. This is the scalar that normalizes the determinant: `normalizeDetScalar y * y` has
determinant `±1`. -/
def normalizeDetScalar : GL m ℝ →* GL m ℝ :=
  (scalar m).comp <| .mk' (fun y ↦ .mk0 (|(y : Matrix m m ℝ).det| ^ (-(Fintype.card m : ℝ)⁻¹))
    (Real.rpow_pos_of_pos (abs_det_pos y) _).ne') fun x y ↦ Units.ext <| by
      simp [abs_mul, Real.mul_rpow]

@[simp]
theorem coe_normalizeDetScalar (y : GL m ℝ) : (normalizeDetScalar y : Matrix m m ℝ) =
    Matrix.scalar m (|(y : Matrix m m ℝ).det| ^ (-(Fintype.card m : ℝ)⁻¹)) :=
  (rfl)

/-- The scalar matrix `normalizeDetScalar y` depends continuously on `y`. -/
@[continuity, fun_prop]
theorem continuous_normalizeDetScalar : Continuous (normalizeDetScalar (m := m)) := by
  refine continuous_scalar.comp (Units.isEmbedding_val₀.continuous_iff.2 ?_)
  exact (Units.continuous_val.matrix_det.abs).rpow_const fun y ↦ .inl (abs_det_pos y).ne'

theorem normalizeDetScalar_mem_posRealSubgroup (y : GL m ℝ) :
    normalizeDetScalar y ∈ Units.posRealSubgroup (Matrix m m ℝ) :=
  Units.mem_posRealSubgroup_iff_exists_algebraMap_eq.2
    ⟨_, Real.rpow_pos_of_pos (abs_det_pos y) _, by
      rw [coe_normalizeDetScalar, Matrix.scalar_apply, Matrix.algebraMap_eq_diagonal,
        Pi.algebraMap_def, Algebra.algebraMap_self_apply]⟩

/-- The determinant of `normalizeDetScalar y` is `|det y|⁻¹`, for matrices of positive size. -/
theorem det_normalizeDetScalar [Nonempty m] (y : GL m ℝ) :
    (normalizeDetScalar y : Matrix m m ℝ).det = |(y : Matrix m m ℝ).det|⁻¹ := by
  have hpow : (|(y : Matrix m m ℝ).det| ^ (-(Fintype.card m : ℝ)⁻¹)) ^ Fintype.card m =
      |(y : Matrix m m ℝ).det|⁻¹ := by
    rw [Real.rpow_neg (abs_nonneg _), inv_pow,
      Real.rpow_inv_natCast_pow (abs_nonneg _) Fintype.card_ne_zero]
  simp [hpow]

/-- The matrix `normalizeDetScalar y * y` has determinant `±1`. -/
theorem abs_det_normalizeDetScalar_mul (y : GL m ℝ) :
    |((normalizeDetScalar y * y : GL m ℝ) : Matrix m m ℝ).det| = 1 := by
  cases isEmpty_or_nonempty m
  · simp
  rw [Units.val_mul, det_mul, det_normalizeDetScalar, abs_mul, abs_inv, abs_abs,
    inv_mul_cancel₀ (abs_det_pos y).ne']

/-- **Uniqueness of the scaling.** A positive scalar matrix `z` for which `z * y` has determinant
`±1` is equal to `normalizeDetScalar y`. -/
theorem normalizeDetScalar_eq_of_mem_posRealSubgroup {y z : GL m ℝ}
    (hz : z ∈ Units.posRealSubgroup (Matrix m m ℝ))
    (h : |((z * y : GL m ℝ) : Matrix m m ℝ).det| = 1) : normalizeDetScalar y = z := by
  refine (mul_inv_eq_one.1 (eq_one_of_mem_posRealSubgroup_of_abs_det_eq_one
    (mul_mem hz (inv_mem (normalizeDetScalar_mem_posRealSubgroup y))) ?_)).symm
  have hzy : z * (normalizeDetScalar y)⁻¹ = z * y * (normalizeDetScalar y * y)⁻¹ := by group
  have h' := abs_det_normalizeDetScalar_mul y
  generalize normalizeDetScalar y * y = w at hzy h'
  rw [hzy, Units.val_mul, det_mul, abs_mul, h, one_mul]
  simp [Ring.inverse_eq_inv', abs_inv, h']

end Matrix.GeneralLinearGroup
