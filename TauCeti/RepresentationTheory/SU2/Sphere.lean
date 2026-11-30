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
of `ℍ[ℝ]`. Reading off the first column of `Quaternion.toComplexMatrix` gives a real-linear
isometric equivalence `ℍ[ℝ] ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2)` (with inverse
`Quaternion.ofFirstColumn`), and composing them yields the first-column homeomorphism
`TauCeti.SU2.firstColHomeomorph : SU2 ≃ₜ S³ ⊂ EuclideanSpace ℂ (Fin 2)`.

Under this homeomorphism, left multiplication by `h ∈ SU(2)` becomes the unitary linear isometry
action `h • ·` on the unit sphere (`TauCeti.SU2.firstColHomeomorph_mul`).

## Main definitions

* `TauCeti.SU2.firstColHomeomorph`: the first-column homeomorphism
  `SU2 ≃ₜ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1`.

## Main results

* `TauCeti.SU2.coe_firstColHomeomorph_apply`, `TauCeti.SU2.coe_firstColHomeomorph_symm_apply`:
  explicit coordinates of `firstColHomeomorph` and its inverse.
* `TauCeti.SU2.firstColHomeomorph_mul`: `firstColHomeomorph` is equivariant under left
  multiplication on `SU(2)`.
-/

public section

noncomputable section

open scoped ComplexConjugate Quaternion

namespace TauCeti.SU2

private def quatToEuclideanComplex : ℍ[ℝ] ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toFun q := WithLp.toLp 2 (fun i ↦ Quaternion.toComplexMatrix q i 0)
  invFun z := Quaternion.ofFirstColumn (fun i ↦ z i)
  map_add' p q := by
    ext i
    simp
  map_smul' r q := by
    ext i
    simp
  left_inv q := Quaternion.ofFirstColumn_toComplexMatrix_apply_zero q
  right_inv z := PiLp.ext (Quaternion.toComplexMatrix_ofFirstColumn_apply_zero z)
  norm_map' q := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    dsimp
    rw [Quaternion.toComplexMatrix_apply]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.sq_norm, ← Complex.ofReal_neg, Complex.normSq_add_mul_I]
    rw [sq ‖q‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    ring

private theorem quatToEuclideanComplex_apply (q : ℍ[ℝ]) (i : Fin 2) :
    quatToEuclideanComplex q i = Quaternion.toComplexMatrix q i 0 :=
  (rfl)

/-- The first-column homeomorphism `SU(2) ≃ₜ S³ ⊂ EuclideanSpace ℂ (Fin 2)`. -/
def firstColHomeomorph : SU2 ≃ₜ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  TauCeti.specialUnitaryGroupTwoHomeomorphSphere.trans
    (quatToEuclideanComplex.toHomeomorph.subtype fun q ↦ by simp)

/-- The point of `S³ ⊂ EuclideanSpace ℂ (Fin 2)` attached to `g ∈ SU(2)` is its first column. -/
@[simp]
theorem coe_firstColHomeomorph_apply (g : SU2) :
    (firstColHomeomorph g : EuclideanSpace ℂ (Fin 2)) =
      WithLp.toLp 2 ![((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0),
        ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0)] := by
  rw [firstColHomeomorph, Homeomorph.trans_apply]
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;>
    simp [quatToEuclideanComplex_apply,
      TauCeti.toComplexMatrix_specialUnitaryGroupTwoHomeomorphSphere_apply]

/-- The element of `SU(2)` attached to a point `u` of `S³ ⊂ EuclideanSpace ℂ (Fin 2)` has
first column `u`. -/
@[simp]
theorem coe_firstColHomeomorph_symm_apply
    (u : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (firstColHomeomorph.symm u : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(u : EuclideanSpace ℂ (Fin 2)) 0, -conj ((u : EuclideanSpace ℂ (Fin 2)) 1);
        (u : EuclideanSpace ℂ (Fin 2)) 1, conj ((u : EuclideanSpace ℂ (Fin 2)) 0)] := by
  have hcol : (firstColHomeomorph (firstColHomeomorph.symm u) : EuclideanSpace ℂ (Fin 2)) = u :=
    congrArg Subtype.val (firstColHomeomorph.apply_symm_apply u)
  rw [coe_firstColHomeomorph_apply] at hcol
  have h00 : (firstColHomeomorph.symm u : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      (u : EuclideanSpace ℂ (Fin 2)) 0 := by
    simpa using congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) hcol
  have h10 : (firstColHomeomorph.symm u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
      (u : EuclideanSpace ℂ (Fin 2)) 1 := by
    simpa using congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 1) hcol
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h00, h10, apply_zero_one_eq_neg_conj_one_zero, apply_one_one_eq_conj_zero_zero]

/-- Left multiplication on `SU(2)` corresponds under `firstColHomeomorph` to the natural unitary
action on `S³ ⊂ EuclideanSpace ℂ (Fin 2)`. -/
theorem firstColHomeomorph_mul (h g : SU2) :
    firstColHomeomorph (h * g) = h • firstColHomeomorph g := by
  ext i
  rw [Matrix.coe_specialUnitaryGroup_smul_unitSphere]
  fin_cases i <;>
    simp [coe_firstColHomeomorph_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]

end TauCeti.SU2
