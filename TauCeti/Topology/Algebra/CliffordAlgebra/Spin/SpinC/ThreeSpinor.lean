/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Three
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SpinC.AxisRotation

import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SimplyConnected

/-!
# The spinors of `Spinᶜ(3)` and the stabilizer of a spinor

The spin representation of `Spinᶜ(3)` is a complex plane. Under the isomorphism `φ` of `Spin(3)`
with the unit quaternions (`TauCeti.realSpinThreeEquivQuaternionUnitary`) it is the space `ℍ` of
quaternions, on which `Spin(3)` acts by left multiplication and the central circle by right
multiplication by a circle of unit quaternions. This file constructs it as a real representation,
the **three-dimensional spinors** `TauCeti.ThreeSpinor`, with

`[q, z] • a = φ(q) a φ(c(z))⁻¹`, where `c(z) = Re z + Im z e₂ e₁ ∈ Spin(3)`
(`TauCeti.axisSpinCircle`).

The two facts recorded here say that the unit spinors are the homogeneous space
`Spinᶜ(3) / SO(2)`, for the subgroup `SO(2)` embedded by the lift
`TauCeti.axisSpinCLift : SO(2) → Spinᶜ(3)` of the rotations about the first axis:

* the stabilizer of the spinor `1` is the image of that lift
  (`TauCeti.ThreeSpinor.smul_base_eq_base_iff`), since `[q, z]` fixes `1` exactly when `q = c(z)`,
  and the lift consists of the classes `[c(z), z]`;
* the action on the unit spinors is transitive, and an element of `Spinᶜ(3)` moving `1` to the
  direction of a nonzero spinor `a` can be chosen continuously in `a`
  (`TauCeti.ThreeSpinor.exists_continuousOn_smul_base_eq`).

So a nowhere vanishing spinor on a three-manifold reduces the structure group of a `Spinᶜ` structure
to `SO(2)`, which is an oriented plane field.

## Main definitions

* `TauCeti.ThreeSpinor`: the four-dimensional real representation of `Spinᶜ(3)` on spinors.
* `TauCeti.ThreeSpinor.base`: the spinor `1`.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry* (1989), Chapter I, §5 and Appendix D.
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

/-- **The spinors of `Spinᶜ(3)`**: the quaternions, with `[q, z]` acting by
`a ↦ φ(q) a φ(c(z))⁻¹`, where `φ` identifies `Spin(3)` with the unit quaternions and
`c(z) = Re z + Im z e₂ e₁`. -/
@[expose] def ThreeSpinor : Type := ℍ[ℝ]

namespace ThreeSpinor

instance instNormedAddCommGroup : NormedAddCommGroup ThreeSpinor :=
  inferInstanceAs (NormedAddCommGroup ℍ[ℝ])

instance instNormedSpace : NormedSpace ℝ ThreeSpinor :=
  inferInstanceAs (NormedSpace ℝ ℍ[ℝ])

instance instFiniteDimensional : FiniteDimensional ℝ ThreeSpinor :=
  inferInstanceAs (FiniteDimensional ℝ ℍ[ℝ])

/-- The spinors as quaternions. -/
def toQuaternion : ThreeSpinor ≃ₗᵢ[ℝ] ℍ[ℝ] := LinearIsometryEquiv.refl ℝ ℍ[ℝ]

/-- The spinors have real dimension four. -/
@[simp]
theorem finrank_eq_four : finrank ℝ ThreeSpinor = 4 :=
  toQuaternion.toLinearEquiv.finrank_eq.trans Quaternion.finrank_eq_four

/-- The unit quaternion of `-1 ∈ Spin(3)` is `-1`. -/
private theorem coe_realSpinThreeEquivQuaternionUnitary_negOne :
    (realSpinThreeEquivQuaternionUnitary (spinGroup.negOne _ hQ₃) : ℍ[ℝ]) = -1 := by
  rw [coe_realSpinThreeEquivQuaternionUnitary_apply, ← map_one
    realCliffordThreeZeroEvenEquivQuaternion, ← map_neg]
  congr 1
  apply Subtype.ext
  simp [spinGroup.coe_negOne]

/-- **The spin representation of `Spinᶜ(3)`** on quaternions by real linear maps,
`[q, z] ↦ (a ↦ φ(q) a φ(c(z))⁻¹)`. -/
def rep : realCliffordSpinCGroupZero 3 →* Module.End ℝ ℍ[ℝ] :=
  spinCGroup.lift _ hQ₃
    { toFun p := LinearMap.mulLeftRight ℝ
        ((realSpinThreeEquivQuaternionUnitary p.1 : ℍ[ℝ]),
          star (realSpinThreeEquivQuaternionUnitary (axisSpinCircle p.2) : ℍ[ℝ]))
      map_one' := by ext1 a; simp
      map_mul' p p' := by
        refine LinearMap.ext fun a ↦ ?_
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Submonoid.coe_mul, star_mul,
          LinearMap.mulLeftRight_apply, mul_apply_eq_comp, mul_assoc] }
    (by
      refine LinearMap.ext fun a ↦ ?_
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.mulLeftRight_apply,
        axisSpinCircle_neg_one, coe_realSpinThreeEquivQuaternionUnitary_negOne, star_neg, star_one,
        neg_mul, one_mul, mul_neg, mul_one, neg_neg, one_apply_eq_self])

/-- The representation on the class `[q, z]`. -/
@[simp]
theorem rep_mk (q : spinGroup (realCliffordForm 3 0)) (z : Circle) (a : ℍ[ℝ]) :
    rep (spinCGroup.mk _ hQ₃ (q, z)) a =
      realSpinThreeEquivQuaternionUnitary q * a *
        star (realSpinThreeEquivQuaternionUnitary (axisSpinCircle z) : ℍ[ℝ]) := by
  rw [rep, spinCGroup.lift_mk]
  rfl

/-- `Spinᶜ(3)` acts on the spinors by `[q, z] • a = φ(q) a φ(c(z))⁻¹`
(`TauCeti.ThreeSpinor.toQuaternion_mk_smul`). -/
instance instDistribMulAction :
    DistribMulAction (spinCGroup (realCliffordForm 3 0) hQ₃) ThreeSpinor :=
  DistribMulAction.compHom ℍ[ℝ] rep

/-- The action on spinors is the representation `TauCeti.ThreeSpinor.rep` on quaternions. -/
theorem toQuaternion_smul (g : spinCGroup (realCliffordForm 3 0) hQ₃) (a : ThreeSpinor) :
    toQuaternion (g • a) = rep g (toQuaternion a) :=
  (rfl)

/-- **The action of `Spinᶜ(3)` on spinors**: `[q, z] • a = φ(q) a φ(c(z))⁻¹`. -/
theorem toQuaternion_mk_smul (q : spinGroup (realCliffordForm 3 0)) (z : Circle)
    (a : ThreeSpinor) :
    toQuaternion (spinCGroup.mk _ hQ₃ (q, z) • a) =
      realSpinThreeEquivQuaternionUnitary q * toQuaternion a *
        star (realSpinThreeEquivQuaternionUnitary (axisSpinCircle z) : ℍ[ℝ]) := by
  rw [toQuaternion_smul, rep_mk]

/-- `Spin(3)` acts on spinors by left multiplication by unit quaternions. -/
@[simp]
theorem toQuaternion_ofSpin_smul (q : spinGroup (realCliffordForm 3 0)) (a : ThreeSpinor) :
    toQuaternion (spinCGroup.ofSpin _ hQ₃ q • a) =
      realSpinThreeEquivQuaternionUnitary q * toQuaternion a := by
  rw [spinCGroup.ofSpin_apply, toQuaternion_mk_smul, map_one, map_one, OneMemClass.coe_one,
    star_one, mul_one]

instance instSMulCommClass :
    SMulCommClass (spinCGroup (realCliffordForm 3 0) hQ₃) ℝ ThreeSpinor where
  smul_comm g c a := toQuaternion.injective <| by
    simp only [toQuaternion_smul, map_smul]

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

/-- The spinor `1`, whose stabilizer in `Spinᶜ(3)` is the lift of the rotations about the first
axis (`TauCeti.ThreeSpinor.smul_base_eq_base_iff`). -/
def base : ThreeSpinor := toQuaternion.symm 1

@[simp]
theorem toQuaternion_base : toQuaternion base = 1 :=
  toQuaternion.apply_symm_apply 1

@[simp]
theorem norm_base : ‖base‖ = 1 := by
  rw [← toQuaternion.norm_map, toQuaternion_base, norm_one]

/-- **`Spinᶜ(3)` acts isometrically on spinors.** -/
@[simp]
theorem norm_smul_spinC (g : spinCGroup (realCliffordForm 3 0) hQ₃) (a : ThreeSpinor) :
    ‖g • a‖ = ‖a‖ := by
  obtain ⟨⟨q, z⟩, rfl⟩ := spinCGroup.mk_surjective _ hQ₃ g
  have h (u : unitary ℍ[ℝ]) : ‖(u : ℍ[ℝ])‖ = 1 :=
    mem_sphere_zero_iff_norm.1 ((Quaternion.mem_unitary_iff_mem_sphere_zero_one _).1 u.property)
  rw [← toQuaternion.norm_map, toQuaternion_mk_smul, norm_mul, norm_mul, norm_star, h, h, one_mul,
    mul_one, toQuaternion.norm_map]

/-- **The stabilizer of the spinor `1`** in `Spinᶜ(3)` is the image of the lift
`TauCeti.axisSpinCLift : SO(2) → Spinᶜ(3)` of the rotations about the first axis. -/
theorem smul_base_eq_base_iff (g : spinCGroup (realCliffordForm 3 0) hQ₃) :
    g • base = base ↔ g ∈ axisSpinCLift.range := by
  have key (q : spinGroup (realCliffordForm 3 0)) (z : Circle) :
      spinCGroup.mk _ hQ₃ (q, z) • base = base ↔ q = axisSpinCircle z := by
    rw [← toQuaternion.injective.eq_iff, toQuaternion_mk_smul, toQuaternion_base, mul_one,
      ← Unitary.coe_star, ← Submonoid.coe_mul, OneMemClass.coe_eq_one, Unitary.star_eq_inv,
      mul_inv_eq_one, EmbeddingLike.apply_eq_iff_eq]
  constructor
  · intro h
    obtain ⟨⟨q, z⟩, rfl⟩ := spinCGroup.mk_surjective _ hQ₃ g
    obtain ⟨r, hr⟩ := axisRotationAngle_surjective (z ^ 2)
    exact ⟨r, by rw [axisSpinCLift_eq_mk hr, (key q z).1 h]⟩
  · rintro ⟨r, rfl⟩
    obtain ⟨z, hz⟩ := (axisRotationAngle r).exists_pow_nat_eq two_ne_zero
    rw [axisSpinCLift_eq_mk hz.symm, key]

/-- **`Spinᶜ(3)` acts transitively on the directions of spinors, continuously.** There is a
choice, continuous in the nonzero spinor `a`, of an element of `Spinᶜ(3)` moving `1` to
`a / ‖a‖`. -/
theorem exists_continuousOn_smul_base_eq :
    ∃ g : ThreeSpinor → spinCGroup (realCliffordForm 3 0) hQ₃, ContinuousOn g {0}ᶜ ∧
      ∀ a ≠ 0, g a • base = ‖a‖⁻¹ • a := by
  classical
  -- The unit quaternion of the direction of `a`, as an element of `Spin(3)`.
  let e := Quaternion.unitaryHomeomorphSphere.symm.trans
    realSpinThreeContinuousMulEquivQuaternionUnitary.symm.toHomeomorph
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
  refine ⟨fun a ↦ spinCGroup.ofSpin _ hQ₃ (e (u a)),
    ((spinCGroup.continuous_ofSpin _ _).comp e.continuous).comp_continuousOn huc,
    fun a ha ↦ toQuaternion.injective ?_⟩
  rw [toQuaternion_ofSpin_smul, toQuaternion_base, mul_one, ← hu a ha,
    ← Quaternion.coe_unitaryHomeomorphSphere_symm_apply,
    ← realSpinThreeContinuousMulEquivQuaternionUnitary_apply]
  exact congrArg Subtype.val
    (realSpinThreeContinuousMulEquivQuaternionUnitary.apply_symm_apply _)

end ThreeSpinor

end TauCeti
