/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Evaluation.BlockDet
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ScaledAdjoint
public import Mathlib.LinearAlgebra.Matrix.ToLin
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

/-- A degree bound in the entries of `g` for all projected determinants of
`Matrix.toLin' g` on `ι → K` and of `scaledAdjoint g` on `Matrix ι ι K`. This bound
is independent of the submodule and the projection. -/
def determinantTestDegree (ι : Type*) [Fintype ι] : ℕ :=
  Fintype.card ι + Fintype.card ι * Fintype.card ι * (1 + Fintype.card ι)

theorem determinantTestDegree_def (ι : Type*) [Fintype ι] :
    determinantTestDegree ι =
      Fintype.card ι + Fintype.card ι * Fintype.card ι * (1 + Fintype.card ι) := (rfl)

variable [CommRing K]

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

/-- Each adjugate entry of `g` is a polynomial of degree at most `Fintype.card ι` in the
entries of `g`. -/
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
  refine sum_mem_polynomialsDegLEVia _ fun k _ ↦ ?_
  rw [← Pi.mul_def]
  refine mul_mem_polynomialsDegLEVia ?_ (adjugate_apply_mem_polynomialsDegLEVia k j)
  refine sum_mem_polynomialsDegLEVia _ fun l _ ↦ ?_
  simp_rw [mul_comm _ (A l k)]
  exact const_mul_mem_polynomialsDegLEVia (A l k) (coord_mem_polynomialsDegLEVia (i, l))

/-- Every linear measurement of the scaled conjugate satisfies the entry bound. -/
theorem linearMap_apply_scaledAdjoint_mem_polynomialsDegLEVia (A : Matrix ι ι K)
    (l : Matrix ι ι K →ₗ[K] K) :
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
  refine sum_mem_polynomialsDegLEVia _ fun i _ ↦ ?_
  refine sum_mem_polynomialsDegLEVia _ fun j _ ↦ ?_
  simp_rw [mul_comm _ (l (single i j 1))]
  exact const_mul_mem_polynomialsDegLEVia (l (single i j 1))
    (scaledAdjoint_apply_mem_polynomialsDegLEVia A i j)

/-- A matrix coefficient of the defining representation is linear in the entries. -/
theorem linearMap_apply_toLin'_mem_polynomialsDegLEVia (v : ι → K) (l : (ι → K) →ₗ[K] K) :
    (fun g ↦ l (Matrix.toLin' g.val v)) ∈ polynomialsDegLEVia coordGL 1 := by
  have he (g : GeneralLinearGroup ι K) :
      l (Matrix.toLin' g.val v) =
        ∑ i, (∑ j, g.val i j * v j) * l (Pi.basisFun K ι i) := by
    have h := congrArg l ((Pi.basisFun K ι).sum_repr (Matrix.toLin' g.val v)).symm
    simpa only [map_sum, map_smul, smul_eq_mul, Pi.basisFun_repr] using! h
  simp only [he]
  refine sum_mem_polynomialsDegLEVia _ fun i _ ↦ ?_
  simp_rw [mul_comm _ (l (Pi.basisFun K ι i))]
  refine const_mul_mem_polynomialsDegLEVia _ ?_
  refine sum_mem_polynomialsDegLEVia _ fun j _ ↦ ?_
  simp_rw [mul_comm _ (v j)]
  exact const_mul_mem_polynomialsDegLEVia (v j) (coord_mem_polynomialsDegLEVia (i, j))

/-- The common degree bound holds for all projected determinants of scaled conjugation. -/
theorem blockDet_scaledAdjoint_mem_polynomialsDegLEVia {D : Submodule K (Matrix ι ι K)}
    (π : Matrix ι ι K →ₗ[K] D) :
    (fun g ↦ LinearMap.blockDet π (scaledAdjoint g)) ∈
      polynomialsDegLEVia coordGL (determinantTestDegree ι) := by
  cases subsingleton_or_nontrivial K
  · exact mem_polynomialsDegLEVia_iff.mpr ⟨0, by simp, fun _ ↦ Subsingleton.elim _ _⟩
  refine polynomialsDegLEVia_mono coordGL ?_ (LinearMap.blockDet_mem_polynomialsDegLEVia π
    (A := scaledAdjoint)
    (fun v _ l ↦ linearMap_apply_scaledAdjoint_mem_polynomialsDegLEVia v (l.comp π)))
  rw [determinantTestDegree_def]
  apply le_trans _ (Nat.le_add_left _ _)
  apply Nat.mul_le_mul_right
  simpa only [finrank_matrix, finrank_self, mul_one] using D.finrank_le

/-- The common degree bound holds for all projected determinants on the defining space. -/
theorem blockDet_toLin'_mem_polynomialsDegLEVia {D : Submodule K (ι → K)}
    (π : (ι → K) →ₗ[K] D) :
    (fun g ↦ LinearMap.blockDet π (Matrix.toLin' g.val)) ∈
      polynomialsDegLEVia coordGL (determinantTestDegree ι) := by
  cases subsingleton_or_nontrivial K
  · exact mem_polynomialsDegLEVia_iff.mpr ⟨0, by simp, fun _ ↦ Subsingleton.elim _ _⟩
  refine polynomialsDegLEVia_mono coordGL ?_ (LinearMap.blockDet_mem_polynomialsDegLEVia π
    (A := fun g : GeneralLinearGroup ι K ↦ Matrix.toLin' g.val)
    (fun v _ l ↦ linearMap_apply_toLin'_mem_polynomialsDegLEVia v (l.comp π)))
  rw [mul_one]
  rw [determinantTestDegree_def]
  apply le_trans _ (Nat.le_add_right _ _)
  simpa only [finrank_pi] using D.finrank_le

end InvariantDeterminants

end TauCeti
