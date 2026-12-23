/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Matrix.PEquiv
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Matrix.Basic

/-!
# Matrices of reindexing isometries of model spaces

A bijection `e : J ≃ I` of discrete index types identifies the model spaces `C₀(J, R)` and
`C₀(I, R)` by `f ↦ f ∘ e⁻¹`. This is the linear isometry `ZeroAtInftyContinuousMap.congrLeft`, and
it sends `single j 1` to `single (e j) 1`. Its output-first matrix therefore has the entry `1` at
the positions `(e j, j)` and zeros elsewhere: it is the matrix of the inverse bijection
`e.symm : I ≃ J` in Mathlib's convention `PEquiv.toMatrix`, whose rows are indexed by the source.
The inverse isometry has the transposed matrix, and composing an operator with a reindexing on
either side permutes the rows or the columns of its matrix.

Conversely, an operator whose matrix has exactly one entry `1` in every row and every column, and
zeros elsewhere, is the reindexing along a bijection. No bound on the operator is assumed: over a
normed ring an operator is determined by its matrix.

## Main results

* `ContinuousLinearMap.matrixCoeff_congrLeft`, `ContinuousLinearMap.matrixCoeff_congrLeft_apply`:
  the matrix of a reindexing isometry.
* `ContinuousLinearMap.matrixCoeff_congrLeft_symm`: the matrix of the inverse is the transpose.
* `ContinuousLinearMap.matrixCoeff_congrLeft_comp`,
  `ContinuousLinearMap.matrixCoeff_comp_congrLeft`: reindexing the output permutes the rows, and
  reindexing the input permutes the columns.
* `ContinuousLinearMap.exists_eq_congrLeft_iff`: the operators whose matrix is that of a bijection
  are the reindexing isometries.
-/

public section

open ZeroAtInftyContinuousMap
open scoped ZeroAtInfty

namespace ContinuousLinearMap

variable {I J K R : Type*} [TopologicalSpace I] [TopologicalSpace J] [DiscreteTopology J]
  [DecidableEq J] [TopologicalSpace K]

section SeminormedRing

variable [SeminormedRing R]

/-- Reindexing the output of an operator along `e` permutes the rows of its matrix. -/
@[simp]
theorem matrixCoeff_congrLeft_comp (e : I ≃ₜ K) (u : C₀(J, R) →L[R] C₀(I, R)) :
    ((congrLeft R R e : C₀(I, R) →L[R] C₀(K, R)).comp u).matrixCoeff =
      u.matrixCoeff.submatrix e.symm id := by
  ext k j
  simp [matrixCoeff_apply]

/-- Reindexing the input of an operator along `e` permutes the columns of its matrix. -/
@[simp]
theorem matrixCoeff_comp_congrLeft [DiscreteTopology K] [DecidableEq K] (e : K ≃ₜ J)
    (u : C₀(J, R) →L[R] C₀(I, R)) :
    (u.comp (congrLeft R R e : C₀(K, R) →L[R] C₀(J, R))).matrixCoeff =
      u.matrixCoeff.submatrix id e := by
  ext i k
  simp [matrixCoeff_apply]

/-- **The matrix of a reindexing isometry**: reindexing along `e : J ≃ₜ I` has the matrix of the
inverse bijection `e.symm : I ≃ J`, because rows are indexed by output coordinates. -/
theorem matrixCoeff_congrLeft (e : J ≃ₜ I) :
    (congrLeft R R e : C₀(J, R) →L[R] C₀(I, R)).matrixCoeff =
      e.symm.toEquiv.toPEquiv.toMatrix := by
  ext i j
  simp [matrixCoeff_apply, Pi.single_apply]

/-- The matrix of the reindexing isometry along `e` has the entry `1` at the positions `(e j, j)`
and zeros elsewhere. -/
@[simp]
theorem matrixCoeff_congrLeft_apply [DecidableEq I] (e : J ≃ₜ I) (i : I) (j : J) :
    (congrLeft R R e : C₀(J, R) →L[R] C₀(I, R)).matrixCoeff i j = if i = e j then 1 else 0 := by
  simp [matrixCoeff_apply, Pi.single_apply, e.symm_apply_eq]

/-- The matrix of the inverse of a reindexing isometry is the transposed matrix. -/
theorem matrixCoeff_congrLeft_symm [DiscreteTopology I] [DecidableEq I] (e : J ≃ₜ I) :
    ((congrLeft R R e).symm : C₀(I, R) →L[R] C₀(J, R)).matrixCoeff =
      (congrLeft R R e : C₀(J, R) →L[R] C₀(I, R)).matrixCoeff.transpose := by
  ext j i
  simp [e.eq_symm_apply, eq_comm]

end SeminormedRing

/-- **Recognising reindexing isometries**: over a nonzero normed ring, a continuous linear map
between model spaces is the reindexing along a bijection of the index types exactly when the
entries of its matrix are zeros and ones and every row and every column contains exactly one
entry `1`. -/
theorem exists_eq_congrLeft_iff [DiscreteTopology I] [NormedRing R] [Nontrivial R]
    {u : C₀(J, R) →L[R] C₀(I, R)} :
    (∃ e : J ≃ₜ I, u = congrLeft R R e) ↔
      (∀ i j, u.matrixCoeff i j = 0 ∨ u.matrixCoeff i j = 1) ∧
        (∀ i, ∃! j, u.matrixCoeff i j = 1) ∧ ∀ j, ∃! i, u.matrixCoeff i j = 1 := by
  rw [← Matrix.exists_eq_toMatrix_toPEquiv_iff]
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.symm.toEquiv, matrixCoeff_congrLeft e⟩
  · rintro ⟨e, he⟩
    refine ⟨e.symm.toHomeomorphOfDiscrete, matrixCoeff_injective ?_⟩
    rw [he, matrixCoeff_congrLeft]
    ext i j
    simp [Equiv.toHomeomorphOfDiscrete]

end ContinuousLinearMap
