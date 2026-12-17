/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Evaluation.BlockDet
public import TauCeti.Algebra.Algebra.Unipotent
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Degree bounds for determinant tests

Multiplication by the determinant clears the denominator of the
adjoint action. A common degree bound covers projected determinants
on the defining space and on the whole matrix algebra. Every subspace and projection give
determinants in a single finite dimensional space of functions.

## References

G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10.5.
The projected determinant construction here uses matrix entries as coordinates.
-/

public section

open Matrix Module

namespace TauCeti

variable {ι K : Type*} [Fintype ι] [DecidableEq ι]

/-- A uniform bound for both kinds of determinants. -/
def determinantTestDegree (ι : Type*) [Fintype ι] : ℕ :=
  Fintype.card ι + Fintype.card ι * Fintype.card ι * (1 + Fintype.card ι)

theorem determinantTestDegree_def (ι : Type*) [Fintype ι] :
    determinantTestDegree ι =
      Fintype.card ι + Fintype.card ι * Fintype.card ι * (1 + Fintype.card ι) := (rfl)

variable [CommRing K]

/-- Conjugation multiplied by the determinant. -/
noncomputable def scaledAdjoint : GeneralLinearGroup ι K →* End K (Matrix ι ι K) where
  toFun g := g.val.det • Units.conjLinear K g
  map_one' := by simp
  map_mul' := by
    intro g h
    rw [Units.val_mul, Matrix.det_mul, map_mul, smul_mul_assoc, mul_smul_comm, smul_smul]

/-- Evaluation of the determinant multiple of conjugation. -/
theorem scaledAdjoint_eq_det_smul (g : GeneralLinearGroup ι K) :
    scaledAdjoint g = g.val.det • Units.conjLinear K g := (rfl)

/-- The adjugate formula removes inversion from the action. -/
theorem scaledAdjoint_apply (g : GeneralLinearGroup ι K) (A : Matrix ι ι K) :
    scaledAdjoint g A = g.val * A * g.val.adjugate := by
  rw [scaledAdjoint_eq_det_smul, LinearMap.smul_apply, Units.conjLinear_apply,
    Matrix.adjugate_eq_det_smul_of_mul_eq_one g.val_inv, Matrix.mul_smul]

/-- On matrices of determinant one the action is conjugation. -/
theorem scaledAdjoint_eq_conjLinear_of_det_eq_one {g : GeneralLinearGroup ι K}
    (hg : g.val.det = 1) : scaledAdjoint g = Units.conjLinear K g := by
  rw [scaledAdjoint_eq_det_smul, hg, one_smul]

namespace InvariantDeterminants

local notation "coordGL" => (fun g : GeneralLinearGroup ι K ↦ Function.uncurry g.val)

/-- The ordinary determinant satisfies the common degree bound. -/
theorem det_mem_polynomialsDegLEVia_entries : (fun g : GeneralLinearGroup ι K ↦ g.val.det) ∈
    polynomialsDegLEVia coordGL (determinantTestDegree ι) := by
  have hh := det_mem_polynomialsDegLEVia (c := coordGL) (d := 1)
    (A := fun g : GeneralLinearGroup ι K ↦ g.val) (fun i j ↦ coord_mem_polynomialsDegLEVia (i, j))
  refine polynomialsDegLEVia_mono coordGL ?_ hh
  rw [mul_one]
  rw [determinantTestDegree_def]
  exact Nat.le_add_right _ _

/-- Each adjugate entry is a determinant with one constant row. -/
theorem adjugate_apply_mem_polynomialsDegLEVia (i j : ι) :
    (fun g : GeneralLinearGroup ι K ↦ g.val.adjugate i j) ∈
      polynomialsDegLEVia coordGL (Fintype.card ι) := by
  simp only [Matrix.adjugate_apply]
  rw [← Nat.mul_one (Fintype.card ι)]
  apply det_mem_polynomialsDegLEVia
  intro a b
  by_cases ha : a = j
  · simp only [Matrix.updateRow_apply, ha]
    exact const_mem_polynomialsDegLEVia _
  · simp only [Matrix.updateRow_apply, ha]
    exact coord_mem_polynomialsDegLEVia (c := coordGL) (a, b)

/-- Each entry after the scaled conjugation has degree at most the size plus one. -/
theorem scaledAdjoint_apply_mem_polynomialsDegLEVia (A : Matrix ι ι K) (i j : ι) :
    (fun g ↦ scaledAdjoint g A i j) ∈ polynomialsDegLEVia coordGL (1 + Fintype.card ι) := by
  simp only [scaledAdjoint_apply, Matrix.mul_apply]
  rw [← Finset.sum_fn]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [← Pi.mul_def]
  refine mul_mem_polynomialsDegLEVia ?_ (adjugate_apply_mem_polynomialsDegLEVia k j)
  rw [← Finset.sum_fn]
  refine Submodule.sum_mem _ fun l _ ↦ ?_
  simp_rw [mul_comm _ (A l k)]
  exact (polynomialsDegLEVia coordGL 1).smul_mem (A l k) (coord_mem_polynomialsDegLEVia (i, l))

/-- Every linear measurement of the scaled conjugate satisfies the entry bound. -/
theorem linear_scaledAdjoint_mem_polynomialsDegLEVia (A : Matrix ι ι K) (l : Matrix ι ι K →ₗ[K] K) :
    (fun g ↦ l (scaledAdjoint g A)) ∈ polynomialsDegLEVia coordGL (1 + Fintype.card ι) := by
  have he (g : GeneralLinearGroup ι K) :
      l (scaledAdjoint g A) = ∑ i, ∑ j, scaledAdjoint g A i j * l (single i j 1) := by
    conv_lhs => rw [matrix_eq_sum_single (scaledAdjoint g A), map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
  simp only [he]
  rw [← Finset.sum_fn]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [← Finset.sum_fn]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  simp_rw [mul_comm _ (l (single i j 1))]
  exact (polynomialsDegLEVia coordGL _).smul_mem (l (single i j 1))
    (scaledAdjoint_apply_mem_polynomialsDegLEVia A i j)

end InvariantDeterminants

section Field

variable {𝕜 : Type*} [Field 𝕜]

namespace InvariantDeterminants

local notation "coordGL" => (fun g : GeneralLinearGroup ι 𝕜 ↦ Function.uncurry g.val)

/-- The common degree bound holds for all projected determinants of scaled conjugation. -/
theorem blockDet_scaledAdjoint_mem_polynomialsDegLEVia {D : Submodule 𝕜 (Matrix ι ι 𝕜)}
    (π : Matrix ι ι 𝕜 →ₗ[𝕜] D) :
    (fun g ↦ LinearMap.blockDet π (scaledAdjoint g)) ∈
      polynomialsDegLEVia coordGL (determinantTestDegree ι) := by
  refine polynomialsDegLEVia_mono coordGL ?_ (LinearMap.blockDet_mem_polynomialsDegLEVia π
    (A := scaledAdjoint) (fun v _ l ↦ linear_scaledAdjoint_mem_polynomialsDegLEVia v (l.comp π)))
  rw [determinantTestDegree_def]
  apply le_trans _ (Nat.le_add_left _ _)
  apply Nat.mul_le_mul_right
  simpa only [finrank_matrix, finrank_self, mul_one] using D.finrank_le

/-- A matrix coefficient of the defining representation is linear in the entries. -/
theorem linear_toLin_mem_polynomialsDegLEVia (v : ι → 𝕜) (l : (ι → 𝕜) →ₗ[𝕜] 𝕜) :
    (fun g ↦ l (Matrix.toLin' g.val v)) ∈ polynomialsDegLEVia coordGL 1 := by
  have he (g : GeneralLinearGroup ι 𝕜) :
      l (Matrix.toLin' g.val v) =
        ∑ i, (∑ j, g.val i j * v j) * l (Pi.basisFun 𝕜 ι i) := by
    have h := congrArg l ((Pi.basisFun 𝕜 ι).sum_repr (Matrix.toLin' g.val v)).symm
    simpa only [map_sum, map_smul, smul_eq_mul, Pi.basisFun_repr] using! h
  simp only [he]
  rw [← Finset.sum_fn]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  simp_rw [mul_comm _ (l (Pi.basisFun 𝕜 ι i))]
  -- A scalar acts on a function pointwise, so the sum on this row is a scalar multiple.
  change l (Pi.basisFun 𝕜 ι i) • (fun g : GeneralLinearGroup ι 𝕜 ↦ ∑ j, g.val i j * v j) ∈ _
  refine Submodule.smul_mem _ _ ?_
  rw [← Finset.sum_fn]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  simp_rw [mul_comm _ (v j)]
  exact (polynomialsDegLEVia coordGL 1).smul_mem (v j) (coord_mem_polynomialsDegLEVia (i, j))

/-- The common degree bound holds for all projected determinants on the defining space. -/
theorem blockDet_toLin_mem_polynomialsDegLEVia {D : Submodule 𝕜 (ι → 𝕜)} (π : (ι → 𝕜) →ₗ[𝕜] D) :
    (fun g ↦ LinearMap.blockDet π (Matrix.toLin' g.val)) ∈
      polynomialsDegLEVia coordGL (determinantTestDegree ι) := by
  refine polynomialsDegLEVia_mono coordGL ?_ (LinearMap.blockDet_mem_polynomialsDegLEVia π
    (A := fun g : GeneralLinearGroup ι 𝕜 ↦ Matrix.toLin' g.val)
    (fun v _ l ↦ linear_toLin_mem_polynomialsDegLEVia v (l.comp π)))
  rw [mul_one]
  rw [determinantTestDegree_def]
  apply le_trans _ (Nat.le_add_right _ _)
  simpa only [finrank_pi] using D.finrank_le

end InvariantDeterminants

end Field

end TauCeti
