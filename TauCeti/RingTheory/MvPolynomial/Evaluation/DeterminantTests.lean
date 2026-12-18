/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Evaluation.BlockDet
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DetConjLinear
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.LinearAlgebra.Matrix.StdBasis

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
`Matrix.toLin' g` on `ι → K` and of `detConjLinear g` on `Matrix ι ι K`. This bound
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
theorem adjugate_apply_mem_polynomialsDegLEVia {G : Type*}
    (M : G → Matrix ι ι K) (i j : ι) :
    (fun g ↦ (M g).adjugate i j) ∈
      polynomialsDegLEVia (fun g ↦ Function.uncurry (M g)) (Fintype.card ι) := by
  simp only [Matrix.adjugate_apply]
  rw [← Nat.mul_one (Fintype.card ι)]
  apply det_mem_polynomialsDegLEVia
  intro a b
  by_cases ha : a = j
  · simp only [Matrix.updateRow_apply, ha]
    exact const_mem_polynomialsDegLEVia _
  · simp only [Matrix.updateRow_apply, ha]
    exact coord_mem_polynomialsDegLEVia (c := (fun g ↦ Function.uncurry (M g))) (a, b)

/-- The entries of `M A adjugate(M)` have degree at most the matrix size plus one
in the entries of `M`, even when `M` is singular. -/
theorem mul_mul_adjugate_apply_mem_polynomialsDegLEVia {G : Type*}
    (M : G → Matrix ι ι K) (A : Matrix ι ι K) (i j : ι) :
    (fun g ↦ (M g * A * (M g).adjugate) i j) ∈
      polynomialsDegLEVia (fun g ↦ Function.uncurry (M g)) (1 + Fintype.card ι) := by
  simp only [Matrix.mul_apply]
  refine sum_mem_polynomialsDegLEVia _ fun k _ ↦ ?_
  rw [← Pi.mul_def]
  refine mul_mem_polynomialsDegLEVia ?_ (adjugate_apply_mem_polynomialsDegLEVia M k j)
  refine sum_mem_polynomialsDegLEVia _ fun l _ ↦ ?_
  simp_rw [mul_comm _ (A l k)]
  exact Submodule.smul_mem _ (A l k)
    (coord_mem_polynomialsDegLEVia (c := fun g ↦ Function.uncurry (M g)) (i, l))

/-- Every linear measurement of the scaled conjugate satisfies the entry bound. -/
theorem linearMap_apply_detConjLinear_mem_polynomialsDegLEVia (A : Matrix ι ι K)
    (l : Matrix ι ι K →ₗ[K] K) :
    (fun g ↦ l (detConjLinear g A)) ∈ polynomialsDegLEVia coordGL (1 + Fintype.card ι) := by
  refine linearMap_apply_mem_polynomialsDegLEVia_of_basis (Matrix.stdBasis K ι ι) ?_ l
  rintro ⟨i, j⟩
  simp only [Matrix.stdBasis_repr_apply, detConjLinear_apply]
  exact mul_mul_adjugate_apply_mem_polynomialsDegLEVia
    (fun g : GeneralLinearGroup ι K ↦ g.val) A i j

/-- A matrix coefficient of the defining representation is linear in the entries. -/
theorem linearMap_apply_toLin'_mem_polynomialsDegLEVia (v : ι → K) (l : (ι → K) →ₗ[K] K) :
    (fun g ↦ l (Matrix.toLin' g.val v)) ∈ polynomialsDegLEVia coordGL 1 := by
  refine linearMap_apply_mem_polynomialsDegLEVia_of_basis (Pi.basisFun K ι) ?_ l
  intro i
  simp only [Pi.basisFun_repr]
  change (fun g ↦ g.val.mulVec v i) ∈ polynomialsDegLEVia coordGL 1
  simp only [Matrix.mulVec, dotProduct]
  refine sum_mem_polynomialsDegLEVia _ fun j _ ↦ ?_
  simp_rw [mul_comm _ (v j)]
  exact Submodule.smul_mem _ (v j) (coord_mem_polynomialsDegLEVia (c := coordGL) (i, j))

/-- The common degree bound holds for all projected determinants of scaled conjugation. -/
theorem blockDet_detConjLinear_mem_polynomialsDegLEVia {D : Submodule K (Matrix ι ι K)}
    (π : Matrix ι ι K →ₗ[K] D) :
    (fun g ↦ LinearMap.blockDet π (detConjLinear g)) ∈
      polynomialsDegLEVia coordGL (determinantTestDegree ι) := by
  cases subsingleton_or_nontrivial K
  · exact mem_polynomialsDegLEVia_of_subsingleton _
  refine polynomialsDegLEVia_mono coordGL ?_ (LinearMap.blockDet_mem_polynomialsDegLEVia π
    (A := detConjLinear)
    (fun v _ l ↦ linearMap_apply_detConjLinear_mem_polynomialsDegLEVia v (l.comp π)))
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
  · exact mem_polynomialsDegLEVia_of_subsingleton _
  refine polynomialsDegLEVia_mono coordGL ?_ (LinearMap.blockDet_mem_polynomialsDegLEVia π
    (A := fun g : GeneralLinearGroup ι K ↦ Matrix.toLin' g.val)
    (fun v _ l ↦ linearMap_apply_toLin'_mem_polynomialsDegLEVia v (l.comp π)))
  rw [mul_one]
  rw [determinantTestDegree_def]
  apply le_trans _ (Nat.le_add_right _ _)
  simpa only [finrank_pi] using D.finrank_le

end InvariantDeterminants

end TauCeti
