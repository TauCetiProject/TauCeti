/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinC.AxisRotation
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.CircleLift

/-!
# Continuity of the `Spinᶜ` lift of the rotations about an axis

The rotations of `ℝ³` about the first coordinate axis, `TauCeti.axisRotationGroup`, carry the
topology of a subgroup of the orthogonal group of `ℝ³`, with the operator norm topology. The lift
`TauCeti.axisSpinCLift : SO(2) → Spinᶜ(3)` is continuous (`TauCeti.continuous_axisSpinCLift`):
it is the continuous plane lift `CliffordAlgebra.spinCCircle` composed with the angle
`TauCeti.axisRotationAngle`, which is continuous (`TauCeti.continuous_axisRotationAngle`).
Continuity is what lets the lift change the structure group of the principal `SO(2)`-bundle of
frames adapted to a unit vector field on an oriented three-dimensional bundle.

## Main definitions

* `TauCeti.axisSpinCLiftContinuousMonoidHom`: the lift as a continuous homomorphism.

## Main results

* `TauCeti.continuous_axisSpinCircle`: the circle of `Spin(3)` over these rotations is continuous.
* `TauCeti.continuous_axisSpinCLift`: the `Spinᶜ` lift of the rotations about the first axis is
  continuous.
-/

public section

noncomputable section

open CliffordAlgebra

namespace TauCeti

/-- The circle `TauCeti.axisSpinCircle : U(1) → Spin(3)` is continuous. -/
@[fun_prop]
theorem continuous_axisSpinCircle : Continuous axisSpinCircle := by
  rw [axisSpinCircle_eq_spinCircle]
  exact continuous_spinCircle _ _ _

/-- **The `Spinᶜ` lift of the rotations about the first axis is continuous.** -/
@[fun_prop]
theorem continuous_axisSpinCLift : Continuous axisSpinCLift := by
  rw [axisSpinCLift_eq_comp]
  exact (continuous_spinCCircle _ _ _).comp continuous_axisRotationAngle

/-- The lift `TauCeti.axisSpinCLift` of the rotations about the first axis to `Spinᶜ(3)`, as a
continuous homomorphism. It is exposed so that its underlying homomorphism is
`TauCeti.axisSpinCLift` by definition, which is what the extension of structure group along it is
stated with. -/
@[expose] noncomputable def axisSpinCLiftContinuousMonoidHom :
    axisRotationGroup →ₜ*
      spinCGroup (realCliffordForm 3 0) (nondegenerate_realCliffordForm 3 0).ne_zero :=
  ⟨axisSpinCLift, continuous_axisSpinCLift⟩

@[simp]
theorem axisSpinCLiftContinuousMonoidHom_apply (g : axisRotationGroup) :
    axisSpinCLiftContinuousMonoidHom g = axisSpinCLift g :=
  (rfl)

end TauCeti
