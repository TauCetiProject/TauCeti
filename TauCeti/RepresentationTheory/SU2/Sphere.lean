/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.RepresentationTheory.SU2.Basic
public import TauCeti.Topology.Algebra.Quaternion.Unitary

/-!
# `SU(2)` as the unit sphere in `ℂ²`

Via `TauCeti.specialUnitaryGroupTwoHomeomorphSphere`, `SU(2)` is homeomorphic to the unit sphere
of `ℍ[ℝ]`. Reading off the first column of `Quaternion.toComplexMatrix` gives the real-linear
isometric equivalence `Quaternion.firstColumnLinearIsometryEquiv :`
`ℍ[ℝ] ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2)` (`TauCeti/Algebra/Quaternion/ComplexMatrix.lean`),
and composing them yields the first-column homeomorphism
`TauCeti.SU2.firstColumnHomeomorphSphere : SU2 ≃ₜ S³ ⊂ EuclideanSpace ℂ (Fin 2)`.

Under this homeomorphism, left multiplication by `h ∈ SU(2)` becomes the unitary linear isometry
action `h • ·` on the unit sphere (`TauCeti.SU2.firstColumnHomeomorphSphere_mul`).

## Main definitions

* `TauCeti.SU2.firstColumnHomeomorphSphere`: the first-column homeomorphism
  `SU2 ≃ₜ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1`.

## Main results

* `TauCeti.SU2.coe_firstColumnHomeomorphSphere_apply`,
  `TauCeti.SU2.coe_firstColumnHomeomorphSphere_symm_apply`: explicit coordinates of
  `firstColumnHomeomorphSphere` and its inverse.
* `TauCeti.SU2.firstColumnHomeomorphSphere_mul`: `firstColumnHomeomorphSphere` is equivariant
  under left multiplication on `SU(2)`.
-/

public section

noncomputable section

open scoped ComplexConjugate Quaternion

namespace TauCeti.SU2

/-- The first-column homeomorphism `SU(2) ≃ₜ S³ ⊂ EuclideanSpace ℂ (Fin 2)`. -/
def firstColumnHomeomorphSphere : SU2 ≃ₜ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  TauCeti.specialUnitaryGroupTwoHomeomorphSphere.trans
    (Quaternion.firstColumnLinearIsometryEquiv.toHomeomorph.subtype fun q ↦ by
      simp [-Quaternion.firstColumnLinearIsometryEquiv_apply])

/-- The point of `S³ ⊂ EuclideanSpace ℂ (Fin 2)` attached to `g ∈ SU(2)` is its first column. -/
@[simp]
theorem coe_firstColumnHomeomorphSphere_apply (g : SU2) :
    (firstColumnHomeomorphSphere g : EuclideanSpace ℂ (Fin 2)) =
      WithLp.toLp 2 ![((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0),
        ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0)] := by
  rw [firstColumnHomeomorphSphere, Homeomorph.trans_apply]
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;>
    simp [TauCeti.toComplexMatrix_specialUnitaryGroupTwoHomeomorphSphere_apply]

/-- The element of `SU(2)` attached to a point `u` of `S³ ⊂ EuclideanSpace ℂ (Fin 2)` has
first column `u`. -/
@[simp]
theorem coe_firstColumnHomeomorphSphere_symm_apply
    (u : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (firstColumnHomeomorphSphere.symm u : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(u : EuclideanSpace ℂ (Fin 2)) 0, -conj ((u : EuclideanSpace ℂ (Fin 2)) 1);
        (u : EuclideanSpace ℂ (Fin 2)) 1, conj ((u : EuclideanSpace ℂ (Fin 2)) 0)] := by
  have hcol :
      (firstColumnHomeomorphSphere (firstColumnHomeomorphSphere.symm u) :
          EuclideanSpace ℂ (Fin 2)) = u :=
    congrArg Subtype.val (firstColumnHomeomorphSphere.apply_symm_apply u)
  rw [coe_firstColumnHomeomorphSphere_apply] at hcol
  have h00 : (firstColumnHomeomorphSphere.symm u : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      (u : EuclideanSpace ℂ (Fin 2)) 0 := by
    simpa using congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) hcol
  have h10 : (firstColumnHomeomorphSphere.symm u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
      (u : EuclideanSpace ℂ (Fin 2)) 1 := by
    simpa using congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 1) hcol
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h00, h10, apply_zero_one_eq_neg_conj_one_zero, apply_one_one_eq_conj_zero_zero]

/-- Left multiplication on `SU(2)` corresponds under `firstColumnHomeomorphSphere` to the natural
unitary action on `S³ ⊂ EuclideanSpace ℂ (Fin 2)`. -/
theorem firstColumnHomeomorphSphere_mul (h g : SU2) :
    firstColumnHomeomorphSphere (h * g) = h • firstColumnHomeomorphSphere g := by
  ext i
  rw [Matrix.coe_specialUnitaryGroup_smul_unitSphere]
  fin_cases i <;>
    simp [coe_firstColumnHomeomorphSphere_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]

end TauCeti.SU2
