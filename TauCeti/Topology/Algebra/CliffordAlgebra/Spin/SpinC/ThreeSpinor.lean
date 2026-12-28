/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinC.ThreeSpinor
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SpinC.Basic
import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Real.Euclidean
import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SimplyConnected

/-!
# The action of `Spinᶜ(3)` on the unit spinors

The action of `Spinᶜ(3)` on its spinors `TauCeti.ThreeSpinor` is continuous. It is transitive on the
unit sphere, a three-sphere, since already `Spin(3)`, the group of unit quaternions, is; in fact the
orbit map `c ↦ c • 1` onto the unit sphere has a continuous section
(`TauCeti.ThreeSpinor.exists_continuousMap_smul_one_eq`). The stabilizer of the spinor `1` is the
circle of the lifts of the rotations about the first axis
(`TauCeti.ThreeSpinor.smul_one_eq_one_iff`). So the unit spinors are the homogeneous space
`Spinᶜ(3) / U(1)`, and a nowhere-zero spinor field reduces the structure group of a principal
`Spinᶜ(3)`-bundle to the circle.

## Main results

* The instance `ContinuousSMul (realCliffordSpinCGroupZero 3) ThreeSpinor`.
* `TauCeti.ThreeSpinor.exists_continuousMap_smul_one_eq`: a continuous section of the orbit map of
  the spinor `1`.
* `TauCeti.ThreeSpinor.smul_one_eq_one_iff`: the stabilizer of the spinor `1`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter I
  and Appendix D.
-/

public section

noncomputable section

open CliffordAlgebra Metric
open scoped Quaternion

namespace TauCeti.ThreeSpinor

/-- The proof that the standard form on `ℝ³` is nonzero, on which `Spinᶜ(3)` depends. -/
local notation "hQ₃" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 3 0)

/-- `Spinᶜ(3)` acts continuously on its spinors. -/
instance : ContinuousSMul (realCliffordSpinCGroupZero 3) ThreeSpinor where
  continuous_smul := by
    have hq : IsOpenQuotientMap (spinCGroup.mk (realCliffordForm 3 0) hQ₃) := by
      rw [spinCGroup.coe_mk]
      exact QuotientGroup.isOpenQuotientMap_mk
    refine (hq.prodMap .id).isQuotientMap.continuous_iff.2 ?_
    have hx : Continuous fun p : (spinGroup (realCliffordForm 3 0) × Circle) × ThreeSpinor ↦
        (realSpinThreeEquivQuaternionUnitary p.1.1 : ℍ[ℝ]) :=
      continuous_subtypeVal.comp
        (continuous_realSpinThreeEquivQuaternionUnitary.comp continuous_fst.fst)
    have hz : Continuous fun p : (spinGroup (realCliffordForm 3 0) × Circle) × ThreeSpinor ↦
        (p.1.2 : ℂ) := continuous_subtypeVal.comp continuous_fst.snd
    have hj : Continuous fun p : (spinGroup (realCliffordForm 3 0) × Circle) × ThreeSpinor ↦
        (p.1.2 : ℂ).re • (1 : ℍ[ℝ]) + (p.1.2 : ℂ).im • ⟨0, 0, 1, 0⟩ :=
      ((Complex.continuous_re.comp hz).smul continuous_const).add
        ((Complex.continuous_im.comp hz).smul continuous_const)
    refine (toQuaternion.symm.continuous.comp
      ((hx.mul (toQuaternion.continuous.comp continuous_snd)).mul hj)).congr fun ⟨⟨x, z⟩, ψ⟩ ↦ ?_
    apply toQuaternion.injective
    refine (toQuaternion.apply_symm_apply _).trans (.trans ?_ (toQuaternion_mk_smul x z ψ).symm)
    refine congrArg ((realSpinThreeEquivQuaternionUnitary x : ℍ[ℝ]) * toQuaternion ψ * ·) ?_
    ext <;> simp

/-- **`Spinᶜ(3)` acts transitively on the unit spinors**, continuously: there is a continuous map
`g` from the unit spinors to `Spinᶜ(3)` such that `g u` moves the spinor `1` to `u`. -/
theorem exists_continuousMap_smul_one_eq :
    ∃ g : C(sphere (0 : ThreeSpinor) 1, realCliffordSpinCGroupZero 3),
      ∀ u, g u • (1 : ThreeSpinor) = u := by
  let j : C(sphere (0 : ThreeSpinor) 1, sphere (0 : ℍ[ℝ]) 1) :=
    ⟨fun u ↦ ⟨toQuaternion u, by simp⟩, by fun_prop⟩
  refine ⟨⟨fun u ↦ spinCGroup.ofSpin _ hQ₃ (realSpinThreeHomeomorphQuaternionSphere.symm (j u)),
    (spinCGroup.continuous_ofSpin _ _).comp
      (realSpinThreeHomeomorphQuaternionSphere.symm.continuous.comp j.continuous)⟩, fun u ↦ ?_⟩
  apply toQuaternion.injective
  rw [ContinuousMap.coe_mk, toQuaternion_ofSpin_smul,
    ← coe_realSpinThreeHomeomorphQuaternionSphere_apply, Homeomorph.apply_symm_apply,
    toQuaternion_one, mul_one]
  simp [j]

/-- **The stabilizer of the spinor `1`** in `Spinᶜ(3)` is the image of the lift
`TauCeti.axisSpinCLift` of the rotations about the first axis. -/
theorem smul_one_eq_one_iff {c : realCliffordSpinCGroupZero 3} :
    c • (1 : ThreeSpinor) = 1 ↔ c ∈ axisSpinCLift.range := by
  refine ⟨fun hc ↦ ?_, ?_⟩
  · obtain ⟨⟨x, z⟩, rfl⟩ := spinCGroup.mk_surjective _ hQ₃ c
    -- The rotation of `x` fixes `e₀`, the vector of the spinor `1`.
    let r := CliffordAlgebra.realCliffordSpinToEuclideanSpecialOrthogonal 3 x
    have hr (v : EuclideanSpace ℝ (Fin 3)) :
        ((r : unitary (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) v =
        WithLp.toLp 2 ((spinCGroup.toSpecialOrthogonal _ hQ₃ (spinCGroup.mk _ hQ₃ (x, z)) :
          (Fin (3 + 0) → ℝ) ≃ₗ[ℝ] (Fin (3 + 0) → ℝ)) (WithLp.ofLp v)) := by
      rw [spinCGroup.toSpecialOrthogonal_mk, coe_spinToSpecialOrthogonal_apply]
      exact CliffordAlgebra.realCliffordSpinToEuclideanSpecialOrthogonal_apply_apply 3 x v
    have hr₀ : (r : unitary (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) ∈
        axisRotationGroup := by
      refine mem_axisRotationGroup_iff.2 ⟨?_, mem_specialOrthogonalGroup_iff.1 r.property⟩
      rw [hr, ← toVector_one, ← toVector_spinC_smul, hc]
    refine ⟨⟨r, hr₀⟩, (eq_axisSpinCLift_of_smul_one hc ?_).symm⟩
    refine Subtype.ext (LinearEquiv.ext fun v ↦ ?_)
    rw [toSpecialOrthogonal_axisSpinCLift_apply, hr]
  · rintro ⟨g, rfl⟩
    exact axisSpinCLift_smul_one g

end TauCeti.ThreeSpinor
