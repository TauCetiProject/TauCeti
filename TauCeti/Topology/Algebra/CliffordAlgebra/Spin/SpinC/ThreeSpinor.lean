/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinC.ThreeSpinor
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SpinC.AxisRotation

import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SimplyConnected

/-!
# Continuity of the action of `Spinᶜ(3)` on spinors

The group `Spinᶜ(3)` acts on the three-dimensional spinors `TauCeti.ThreeSpinor` by
`[q, z] • a = φ(q) a φ(c(z))⁻¹`, where `φ` identifies `Spin(3)` with the unit quaternions. This file
shows that the action is continuous and that it is transitive on the unit spinors, continuously in
the target. Together with the stabilizer of the spinor `1`
(`TauCeti.ThreeSpinor.smul_base_eq_base_iff`), this says that the unit spinors are the homogeneous
space `Spinᶜ(3) / SO(2)`, for the subgroup `SO(2)` embedded by the lift
`TauCeti.axisSpinCLift : SO(2) → Spinᶜ(3)` of the rotations about the first axis.

So a nowhere vanishing spinor on a three-manifold reduces the structure group of a `Spinᶜ` structure
to `SO(2)`, which is an oriented plane field.

## Main results

* `TauCeti.ThreeSpinor.instContinuousSMul`: `Spinᶜ(3)` acts continuously on spinors.
* `TauCeti.ThreeSpinor.exists_continuousOn_smul_base_eq`: an element of `Spinᶜ(3)` moving `1` to
  the direction of a nonzero spinor `a` can be chosen continuously in `a`.

## References

* P. B. Kronheimer and T. S. Mrowka, *Monopoles and contact structures*, Inventiones
  Mathematicae 130 (1997), 209–255.
-/

public section

noncomputable section

open CliffordAlgebra Module
open scoped Quaternion

namespace TauCeti

/-- The proof that the standard form on `ℝ³` is nonzero, on which `Spinᶜ(3)` depends. -/
local notation "hQ₃" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 3 0)

namespace ThreeSpinor

instance instContinuousSMul :
    ContinuousSMul (spinCGroup (realCliffordForm 3 0) hQ₃) ThreeSpinor where
  continuous_smul := by
    -- Check continuity after the open quotient map `Spin(3) × U(1) → Spinᶜ(3)`.
    refine ((QuotientGroup.isOpenQuotientMap_mk (N := spinCKernel _ hQ₃)).prodMap
      (IsOpenQuotientMap.id (X := ThreeSpinor))).isQuotientMap.continuous_iff.2 ?_
    have h : Continuous fun p : (spinGroup (realCliffordForm 3 0) × Circle) × ThreeSpinor ↦
        toQuaternion.symm ((realSpinThreeEquivQuaternionUnitary p.1.1 : ℍ[ℝ]) * toQuaternion p.2 *
          star (realSpinThreeEquivQuaternionUnitary (axisSpinCircle p.1.2) : ℍ[ℝ])) := by
      have hφ := continuous_subtypeVal.comp continuous_realSpinThreeEquivQuaternionUnitary
      exact toQuaternion.symm.continuous.comp
        (((hφ.comp (continuous_fst.comp continuous_fst)).mul
          (toQuaternion.continuous.comp continuous_snd)).mul
          (hφ.comp (continuous_axisSpinCircle.comp
            (continuous_snd.comp continuous_fst))).star)
    refine h.congr fun p ↦ toQuaternion.injective ?_
    rw [LinearIsometryEquiv.apply_symm_apply]
    rw [Function.comp_apply, Prod.map_fst, Prod.map_snd, id, ← spinCGroup.mk_apply _ hQ₃]
    exact (toQuaternion_mk_smul p.1.1 p.1.2 p.2).symm

/-- **`Spinᶜ(3)` acts transitively on the directions of spinors, continuously.** There is a
choice, continuous in the nonzero spinor `a`, of an element of `Spinᶜ(3)` moving `1` to
`a / ‖a‖`. -/
theorem exists_continuousOn_smul_base_eq :
    ∃ g : ThreeSpinor → spinCGroup (realCliffordForm 3 0) hQ₃, ContinuousOn g {0}ᶜ ∧
      ∀ a ≠ 0, g a • base = ‖a‖⁻¹ • a := by
  classical
  -- The unit quaternion of the direction of `a`.
  let u : ThreeSpinor → Metric.sphere (0 : ℍ[ℝ]) 1 := fun a ↦
    if h : a ≠ 0 then ⟨toQuaternion (‖a‖⁻¹ • a), by
      rw [mem_sphere_zero_iff_norm, toQuaternion.norm_map, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩ else ⟨1, by simp⟩
  have hu (a : ThreeSpinor) (ha : a ≠ 0) : (u a : ℍ[ℝ]) = toQuaternion (‖a‖⁻¹ • a) := by
    simp only [u, dite_eq_left ha]
  have huc : ContinuousOn u {0}ᶜ := by
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 (ContinuousOn.congr ?_ hu)
    exact toQuaternion.continuous.comp_continuousOn
      ((continuous_norm.continuousOn.inv₀ fun a ha ↦ norm_ne_zero_iff.2 ha).smul continuousOn_id)
  refine ⟨fun a ↦ spinCGroup.ofSpin _ hQ₃ (realSpinThreeHomeomorphQuaternionSphere.symm (u a)),
    ((spinCGroup.continuous_ofSpin _ _).comp
      realSpinThreeHomeomorphQuaternionSphere.symm.continuous).comp_continuousOn huc,
    fun a ha ↦ toQuaternion.injective ?_⟩
  rw [toQuaternion_ofSpin_smul, toQuaternion_base, mul_one, ← hu a ha,
    ← coe_realSpinThreeHomeomorphQuaternionSphere_apply, Homeomorph.apply_symm_apply]

end ThreeSpinor

end TauCeti
