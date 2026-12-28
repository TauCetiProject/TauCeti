/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.AxisRotation
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Rotation
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.UniversalCover

import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Real.Euclidean
import Mathlib.Tactic

/-!
# The axial clutching map and its parity

The circle acts on the last two coordinates of real three-space by positive complex
multiplication, fixing the first coordinate. We identify its based map on fundamental groups
with integer reduction modulo two using the native matrix special orthogonal group.
The positive loop lifts to the Spin half-angle path of the ordered pair (e₂, e₁). Winding
parity determines whether an axial transition represents the nontrivial `SO(3)` clutching class
for sphere bundles over `S²`.

## References

* S. K. Donaldson and P. B. Kronheimer, The Geometry of Four-Manifolds,
  Clarendon Press, 1990, §1.1.2(iv), p. 4.
-/

public section

noncomputable section

open Matrix _root_.CliffordAlgebra
open scoped unitInterval Real

namespace TauCeti

/-- The positive half-angle path in Spin(3), from the identity to scalar minus one. -/
def axisClutchingSpinPath :
    Path (1 : spinGroup (realCliffordForm 3 0))
      (spinGroup.negOne (realCliffordForm 3 0)
        (nondegenerate_realCliffordForm 3 0).ne_zero) :=
  spinRotationPath (realCliffordForm 3 0) (Pi.single 2 1) (Pi.single 1 1)
    (realCliffordForm_zero_single_one 3 2) (realCliffordForm_zero_single_one 3 1)
    (isOrtho_realCliffordForm_single (by decide) 1 1)

/-- Evaluation of the positive Spin half-angle path. -/
@[simp]
theorem axisClutchingSpinPath_apply (t : I) :
    axisClutchingSpinPath t =
      spinRotation (realCliffordForm 3 0) (Pi.single 2 1) (Pi.single 1 1)
        (realCliffordForm_zero_single_one 3 2) (realCliffordForm_zero_single_one 3 1)
        (isOrtho_realCliffordForm_single (by decide) 1 1) (π * (t : ℝ)) := by
  simp [axisClutchingSpinPath]

end TauCeti

namespace Circle

/-- The plane Spin circle projects to axial rotation by the square of its parameter. -/
theorem spinCircle_projection_eq_axisClutching_sq (z : Circle) :
    (TauCeti.QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm 3).symm
      (realCliffordSpinProjectionZero 3
        (spinCircle (TauCeti.realCliffordForm 3 0) (Pi.single 2 1) (Pi.single 1 1)
          (TauCeti.isOrtho_realCliffordForm_single (by decide) 1 1)
          (by rw [TauCeti.realCliffordForm_zero_single_one,
            TauCeti.realCliffordForm_zero_single_one, mul_one]) z)) =
        TauCeti.axisClutching (z ^ 2) := by
  apply Subtype.ext
  ext i j
  rw [TauCeti.CliffordAlgebra.coe_symm_realCliffordSpinProjectionZero_apply,
    coe_axisClutching]
  fin_cases j
  · rw [spinVectorAction_spinCircle_of_isOrtho _ _
      (TauCeti.isOrtho_realCliffordForm_single (by decide) 1 1)
      (TauCeti.isOrtho_realCliffordForm_single (by decide) 1 1)]
    fin_cases i <;> simp
  · erw [spinVectorAction_spinCircle_right, TauCeti.realCliffordForm_zero_single_one, mul_one]
    fin_cases i <;> simp
  · erw [spinVectorAction_spinCircle_left, TauCeti.realCliffordForm_zero_single_one, mul_one]
    fin_cases i <;> simp

end Circle

namespace unitInterval

/-- Pointwise projection of the positive Spin half-angle path is the positive axial loop. -/
theorem axisClutchingSpinPath_projection (t : I) :
    (TauCeti.QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm 3).symm
      (realCliffordSpinProjectionZero 3 (TauCeti.axisClutchingSpinPath t)) =
        TauCeti.axisClutching (Circle.exp (2 * π * (t : ℝ))) := by
  simp only [TauCeti.axisClutchingSpinPath, spinRotationPath_apply, spinRotation_eq_spinCircle,
    Circle.spinCircle_projection_eq_axisClutching_sq, ← Circle.exp_natCast_mul,
    Nat.cast_ofNat, mul_assoc]

end unitInterval

namespace TauCeti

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
      using (unitInterval.axisClutchingSpinPath_projection t).symm
  exact congrArg Path.Homotopic.Quotient.mk h

end TauCeti

namespace FundamentalGroup

/-- Under the native fundamental-group equivalences, the axial map is reduction modulo two. -/
@[simp]
theorem axisClutching_fundamentalGroup (γ : FundamentalGroup Circle 1) :
    TauCeti.specialOrthogonalGroupFundamentalGroupMulEquiv 3 (by decide)
      (FundamentalGroup.mapOfEq TauCeti.axisClutching.toContinuousMap
        (map_one TauCeti.axisClutching) γ) =
        Multiplicative.ofAdd ((Circle.fundamentalGroupMulEquiv 1 γ).toAdd : ZMod 2) := by
  have hgen : (Circle.fundamentalGroupMulEquiv 1).symm (Multiplicative.ofAdd 1) =
      FundamentalGroup.fromPath (.mk Circle.expLoop) :=
    (Circle.fundamentalGroupMulEquiv 1).symm_apply_eq.2
      Circle.fundamentalGroupMulEquiv_expLoop.symm
  have h : ((TauCeti.specialOrthogonalGroupFundamentalGroupMulEquiv 3
      (by decide)).toMonoidHom.comp
      (FundamentalGroup.mapOfEq TauCeti.axisClutching.toContinuousMap
        (map_one TauCeti.axisClutching))).comp
      (Circle.fundamentalGroupMulEquiv 1).symm.toMonoidHom =
      (Int.castAddHom (ZMod 2)).toMultiplicative := by
    apply MonoidHom.ext_mint
    simpa [hgen] using TauCeti.axisClutching_fundamentalGroup_expLoop
  have hx := DFunLike.congr_fun h (Circle.fundamentalGroupMulEquiv 1 γ)
  simpa using hx

end FundamentalGroup

namespace Int

/-- Every integer winding number, including negative winding, maps to its parity. -/
@[simp]
theorem axisClutching_fundamentalGroup_int (d : ℤ) :
    TauCeti.specialOrthogonalGroupFundamentalGroupMulEquiv 3 (by decide)
      (FundamentalGroup.mapOfEq TauCeti.axisClutching.toContinuousMap
        (map_one TauCeti.axisClutching)
        ((Circle.fundamentalGroupMulEquiv 1).symm (Multiplicative.ofAdd d))) =
      Multiplicative.ofAdd (d : ZMod 2) := by
  simp

/-- The actual integer power of the positive line transition has the prescribed parity. -/
@[simp high]
theorem axisClutching_fundamentalGroup_expLoop_zpow (d : ℤ) :
    TauCeti.specialOrthogonalGroupFundamentalGroupMulEquiv 3 (by decide)
      (FundamentalGroup.mapOfEq TauCeti.axisClutching.toContinuousMap
        (map_one TauCeti.axisClutching)
        (FundamentalGroup.fromPath
          ((Path.Homotopic.Quotient.mk (Circle.expLoop.map (continuous_zpow d))).cast
            (by simp) (by simp)))) = Multiplicative.ofAdd (d : ZMod 2) := by
  rw [FundamentalGroup.axisClutching_fundamentalGroup,
    ← Path.Homotopic.Quotient.mk_cast,
    Circle.fundamentalGroupMulEquiv_fromPath,
    toAdd_ofAdd]
  rw [Circle.degree_congr
      (((Circle.expLoop.map (continuous_zpow d)).cast (by simp) (by simp)) :
        Path (1 : Circle) 1)
      (Circle.expLoop.map (continuous_zpow d)) (fun _ ↦ rfl),
    Circle.degree_map_zpow, Circle.degree_expLoop, mul_one]

/-- The image of an integer winding is trivial exactly when the winding is even. -/
@[simp]
theorem axisClutching_fundamentalGroup_int_eq_one_iff (d : ℤ) :
    FundamentalGroup.mapOfEq TauCeti.axisClutching.toContinuousMap
      (map_one TauCeti.axisClutching)
      ((Circle.fundamentalGroupMulEquiv 1).symm (Multiplicative.ofAdd d)) = 1 ↔ Even d := by
  rw [← (TauCeti.specialOrthogonalGroupFundamentalGroupMulEquiv 3
    (by decide)).map_eq_one_iff, axisClutching_fundamentalGroup_int, ofAdd_eq_one]
  exact ZMod.intCast_eq_zero_iff_even

/-- Both orientations of a once-winding transition give the nonzero clutching class. -/
theorem axisClutching_fundamentalGroup_int_unit (d : ℤ) (hd : d = 1 ∨ d = -1) :
    TauCeti.specialOrthogonalGroupFundamentalGroupMulEquiv 3 (by decide)
      (FundamentalGroup.mapOfEq TauCeti.axisClutching.toContinuousMap
        (map_one TauCeti.axisClutching)
        ((Circle.fundamentalGroupMulEquiv 1).symm (Multiplicative.ofAdd d))) =
      Multiplicative.ofAdd 1 := by
  rcases hd with rfl | rfl
  · simpa only [Int.cast_one] using axisClutching_fundamentalGroup_int 1
  · rw [axisClutching_fundamentalGroup_int]
    exact congrArg Multiplicative.ofAdd (by rw [Int.cast_neg, Int.cast_one]; decide)

end Int
