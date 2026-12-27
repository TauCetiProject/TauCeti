/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.AxisRotation
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Rotation
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Covering.Basic
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.UniversalCover
public import TauCeti.Topology.Algebra.QuadraticForm.RealSpecialOrthogonal

import Mathlib.Topology.Instances.Matrix
import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Real.Euclidean
import Mathlib.Tactic

/-!
# The axial clutching map and its parity

The circle acts on the last two coordinates of real three-space by positive complex
multiplication, fixing the first coordinate. We identify its based map on fundamental groups
with integer reduction modulo two using the native matrix special orthogonal group.
The positive loop lifts to the Spin half-angle path of the ordered pair (e₂, e₁).

This supplies the clutching comparison prerequisite for FourManifolds §1.2.

## References

* S. K. Donaldson and P. B. Kronheimer, The Geometry of Four-Manifolds,
  Clarendon Press, 1990, §1.1.2(iv), p. 4.
-/

public section

noncomputable section

open Matrix _root_.CliffordAlgebra
open scoped unitInterval Real

namespace TauCeti

/-- Positive complex rotation in coordinates 1 and 2, fixing the real axis. -/
def axisClutching : Circle →ₜ* Matrix.specialOrthogonalGroup (Fin 3) ℝ where
  toFun z := ⟨!![1, 0, 0; 0, (z : ℂ).re, -(z : ℂ).im; 0, (z : ℂ).im, (z : ℂ).re], by
    have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, pow_two] using Circle.normSq_coe z
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    constructor
    · rw [Matrix.mem_orthogonalGroup_iff]
      ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
      fin_cases i <;> fin_cases j <;> simp <;> nlinarith [hz]
    · simp only [Matrix.det_fin_three]
      simp
      nlinarith [hz]⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' z w := by
    apply Subtype.ext
    ext i j
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  continuous_toFun := by
    apply continuous_induced_rng.2
    change Continuous fun z : Circle ↦
      (!![1, 0, 0; 0, (z : ℂ).re, -(z : ℂ).im; 0, (z : ℂ).im, (z : ℂ).re] :
        Matrix (Fin 3) (Fin 3) ℝ)
    fun_prop

/-- The matrix of the axial circle action. -/
theorem coe_axisClutching (z : Circle) :
    (axisClutching z : Matrix (Fin 3) (Fin 3) ℝ) =
      !![1, 0, 0; 0, (z : ℂ).re, -(z : ℂ).im; 0, (z : ℂ).im, (z : ℂ).re] := (rfl)

/-- The axial action uses multiplication by the circle element in the complex plane. -/
theorem axisClutching_mulVec (z : Circle) (x : Fin 3 → ℝ) :
    (axisClutching z : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x =
      ![x 0, (z : ℂ).re * x 1 - (z : ℂ).im * x 2,
        (z : ℂ).im * x 1 + (z : ℂ).re * x 2] := by
  rw [coe_axisClutching]
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> simp
  ring

/-- Every point of the real axis is fixed, including the two unit poles. -/
theorem axisClutching_pole (z : Circle) (r : ℝ) :
    (axisClutching z : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 0 r = Pi.single 0 r := by
  rw [axisClutching_mulVec]
  ext i
  fin_cases i <;> simp

/-- The matrix action agrees with the existing Euclidean axis rotation. -/
theorem axisClutching_eq_axisRotate (z : Circle) (x : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 ((axisClutching z : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x.ofLp) =
      axisRotate (z : ℂ) x := by
  rw [axisClutching_mulVec]
  ext i
  fin_cases i <;> simp [axisRotate_apply_zero, axisRotate_apply_one, axisRotate_apply_two]

/-- The positive half-angle path in Spin(3), from the identity to scalar minus one. -/
def axisClutchingSpinPath :
    Path (1 : spinGroup (realCliffordForm 3 0))
      (spinGroup.negOne (realCliffordForm 3 0)
        (nondegenerate_realCliffordForm 3 0).ne_zero) :=
  spinRotationPath (realCliffordForm 3 0) (Pi.single 2 1) (Pi.single 1 1)
    (realCliffordForm_zero_single_one 3 2) (realCliffordForm_zero_single_one 3 1)
    (isOrtho_realCliffordForm_single (by decide) 1 1)

/-- The plane Spin circle projects to axial rotation by the square of its parameter. -/
theorem axisClutching_square_eq_spinCircle_projection (z : Circle) :
    (TauCeti.QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm 3).symm
      (realCliffordSpinProjectionZero 3
        (spinCircle (realCliffordForm 3 0) (Pi.single 2 1) (Pi.single 1 1)
          (isOrtho_realCliffordForm_single (by decide) 1 1)
          (by rw [realCliffordForm_zero_single_one,
            realCliffordForm_zero_single_one, mul_one]) z)) = axisClutching (z ^ 2) := by
  apply Subtype.ext
  ext i j
  rw [CliffordAlgebra.coe_symm_realCliffordSpinProjectionZero_apply, coe_axisClutching]
  fin_cases j
  · rw [spinVectorAction_spinCircle_of_isOrtho _ _
      (isOrtho_realCliffordForm_single (by decide) 1 1)
      (isOrtho_realCliffordForm_single (by decide) 1 1)]
    fin_cases i <;> simp
  · erw [spinVectorAction_spinCircle_right, realCliffordForm_zero_single_one, mul_one]
    fin_cases i <;> simp
  · erw [spinVectorAction_spinCircle_left, realCliffordForm_zero_single_one, mul_one]
    fin_cases i <;> simp

/-- Pointwise projection of the positive Spin half-angle path is the positive axial loop. -/
theorem axisClutchingSpinPath_projection (t : I) :
    (TauCeti.QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm 3).symm
      (realCliffordSpinProjectionZero 3 (axisClutchingSpinPath t)) =
        axisClutching (Circle.exp (2 * π * (t : ℝ))) := by
  simp only [axisClutchingSpinPath, spinRotationPath_apply, spinRotation_eq_spinCircle,
    axisClutching_square_eq_spinCircle_projection, ← Circle.exp_natCast_mul,
    Nat.cast_ofNat, mul_assoc]

/-- The actual positive circle loop maps to the nontrivial class of matrix SO(3). -/
theorem axisClutching_fundamentalGroup_expLoop :
    specialOrthogonalGroupFundamentalGroupMulEquiv 3 (by decide)
      (FundamentalGroup.mapOfEq axisClutching.toContinuousMap (map_one axisClutching)
        (FundamentalGroup.fromPath (.mk Circle.expLoop))) = Multiplicative.ofAdd 1 := by
  apply (specialOrthogonalGroupFundamentalGroupMulEquiv 3 (by decide)).symm.injective
  rw [MulEquiv.symm_apply_apply,
    specialOrthogonalGroupFundamentalGroupMulEquiv_symm_ofAdd_one 3 (by decide)
      axisClutchingSpinPath, FundamentalGroup.mapOfEq_apply]
  congr 1
  have h : (Circle.expLoop.map axisClutching.continuous).cast
      (map_one axisClutching).symm (map_one axisClutching).symm =
      (axisClutchingSpinPath.map
        ((TauCeti.QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm
          3).symm.continuous |>.comp (realCliffordSpinProjectionZero 3).continuous)).cast
          (by simp) (by simp) := by
    apply Path.ext
    funext t
    simpa [Path.cast_coe, Path.map_coe, Function.comp_apply, Circle.expLoop_apply]
      using (axisClutchingSpinPath_projection t).symm
  exact congrArg Path.Homotopic.Quotient.mk h

/-- Under the native fundamental-group equivalences, the axial map is reduction modulo two. -/
theorem axisClutching_fundamentalGroup (γ : FundamentalGroup Circle 1) :
    specialOrthogonalGroupFundamentalGroupMulEquiv 3 (by decide)
      (FundamentalGroup.mapOfEq axisClutching.toContinuousMap (map_one axisClutching) γ) =
        Multiplicative.ofAdd ((Circle.fundamentalGroupMulEquiv 1 γ).toAdd : ZMod 2) := by
  have hgen : (Circle.fundamentalGroupMulEquiv 1).symm (Multiplicative.ofAdd 1) =
      FundamentalGroup.fromPath (.mk Circle.expLoop) :=
    (Circle.fundamentalGroupMulEquiv 1).symm_apply_eq.2
      Circle.fundamentalGroupMulEquiv_expLoop.symm
  have h : ((specialOrthogonalGroupFundamentalGroupMulEquiv 3 (by decide)).toMonoidHom.comp
      (FundamentalGroup.mapOfEq axisClutching.toContinuousMap (map_one axisClutching))).comp
      (Circle.fundamentalGroupMulEquiv 1).symm.toMonoidHom =
      (Int.castAddHom (ZMod 2)).toMultiplicative := by
    apply MonoidHom.ext_mint
    simpa [hgen] using axisClutching_fundamentalGroup_expLoop
  have hx := DFunLike.congr_fun h (Circle.fundamentalGroupMulEquiv 1 γ)
  simpa using hx

/-- Every integer winding number, including negative winding, maps to its parity. -/
theorem axisClutching_fundamentalGroup_int (d : ℤ) :
    specialOrthogonalGroupFundamentalGroupMulEquiv 3 (by decide)
      (FundamentalGroup.mapOfEq axisClutching.toContinuousMap (map_one axisClutching)
        ((Circle.fundamentalGroupMulEquiv 1).symm (Multiplicative.ofAdd d))) =
      Multiplicative.ofAdd (d : ZMod 2) := by
  simpa using axisClutching_fundamentalGroup
    ((Circle.fundamentalGroupMulEquiv 1).symm (Multiplicative.ofAdd d))

/-- The actual integer power of the positive line transition has the prescribed parity. -/
theorem axisClutching_fundamentalGroup_expLoop_zpow (d : ℤ) :
    specialOrthogonalGroupFundamentalGroupMulEquiv 3 (by decide)
      (FundamentalGroup.mapOfEq axisClutching.toContinuousMap (map_one axisClutching)
        (FundamentalGroup.fromPath (.mk ((Circle.expLoop.map (continuous_zpow d)).cast
          (by simp) (by simp))))) = Multiplicative.ofAdd (d : ZMod 2) := by
  rw [axisClutching_fundamentalGroup, Circle.fundamentalGroupMulEquiv_fromPath,
    toAdd_ofAdd]
  rw [Circle.degree_congr
      (((Circle.expLoop.map (continuous_zpow d)).cast (by simp) (by simp)) :
        Path (1 : Circle) 1)
      (Circle.expLoop.map (continuous_zpow d)) (fun _ ↦ rfl),
    Circle.degree_map_zpow, Circle.degree_expLoop, mul_one]

/-- The image of an integer winding is trivial exactly when the winding is even. -/
theorem axisClutching_fundamentalGroup_int_eq_one_iff (d : ℤ) :
    FundamentalGroup.mapOfEq axisClutching.toContinuousMap (map_one axisClutching)
      ((Circle.fundamentalGroupMulEquiv 1).symm (Multiplicative.ofAdd d)) = 1 ↔ Even d := by
  rw [← (specialOrthogonalGroupFundamentalGroupMulEquiv 3 (by decide)).map_eq_one_iff,
    axisClutching_fundamentalGroup_int]
  change (d : ZMod 2) = 0 ↔ Even d
  exact ZMod.intCast_eq_zero_iff_even

/-- Both orientations of a once-winding transition give the nonzero clutching class. -/
theorem axisClutching_fundamentalGroup_int_unit (d : ℤ) (hd : d = 1 ∨ d = -1) :
    specialOrthogonalGroupFundamentalGroupMulEquiv 3 (by decide)
      (FundamentalGroup.mapOfEq axisClutching.toContinuousMap (map_one axisClutching)
        ((Circle.fundamentalGroupMulEquiv 1).symm (Multiplicative.ofAdd d))) =
      Multiplicative.ofAdd 1 := by
  rcases hd with rfl | rfl
  · simpa only [Int.cast_one] using axisClutching_fundamentalGroup_int 1
  · rw [axisClutching_fundamentalGroup_int]
    change (-1 : ZMod 2) = 1
    decide

end TauCeti
