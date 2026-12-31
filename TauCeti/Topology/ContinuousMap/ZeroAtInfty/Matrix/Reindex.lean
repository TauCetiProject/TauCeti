/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Matrix.PEquiv
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Matrix.Basic

/-!
# Matrices of reindexing operators

Let `R` be a seminormed ring and `I`, `J` discrete index types. A bijection `e : J ≃ I`, viewed
as a homeomorphism (`Equiv.toHomeomorphOfDiscrete`), reindexes null families by the
isometry `ZeroAtInftyContinuousMap.congrLeft R R e : C₀(J, R) ≃ₗᵢ[R] C₀(I, R)`,
`f ↦ f ∘ e.symm`. It sends the coordinate vector `single j 1` to `single (e j) 1`, so its
output-first matrix (`ContinuousLinearMap.matrixCoeff`) has the entry `1` in row `i` and column
`j` when `i = e j`, and `0` elsewhere (`ZeroAtInftyContinuousMap.matrixCoeff_congrLeft_apply`).
In Mathlib's notation this is the matrix `e.toEquiv.symm.toPEquiv.toMatrix` of the inverse
bijection (`ZeroAtInftyContinuousMap.matrixCoeff_congrLeft`); for `I = J` it is the permutation
matrix of `e⁻¹`. The inverse reindexing, along `e.symm`, has the transposed matrix
(`ZeroAtInftyContinuousMap.matrixCoeff_congrLeft_symm`).

Conversely, over a normed ring, a continuous linear map `u : C₀(J, R) →L[R] C₀(I, R)` whose matrix
has entries `0` or `1`, with exactly one entry `1` in each row and in each column, is a reindexing
(`ContinuousLinearMap.exists_eq_congrLeft`): a map is determined by its matrix
(`ContinuousLinearMap.matrixCoeff_injective`, which needs the coefficients to be separated), and
such a matrix is the matrix of a bijection (`Matrix.exists_toMatrix_toPEquiv_eq`). Only the input
index type `J` is assumed discrete here, as for the definition of the matrix: the conditions force
the output index type `I` to be discrete, since the singleton of a row is the support of the image
of a coordinate vector. Over a nonzero normed ring this characterises the reindexings
(`ContinuousLinearMap.exists_eq_congrLeft_iff`).

The convention matters: reindexing by `f ↦ f ∘ e` instead, which is `congrLeft` along `e.symm`,
gives the transposed matrix. For a cyclic permutation of three indices the two matrices differ.

## Main results

* `ZeroAtInftyContinuousMap.matrixCoeff_congrLeft_apply`,
  `ZeroAtInftyContinuousMap.matrixCoeff_congrLeft`: the matrix of reindexing along `e`.
* `ZeroAtInftyContinuousMap.matrixCoeff_congrLeft_symm`: the inverse has the transposed matrix.
* `ContinuousLinearMap.eq_congrLeft_iff_matrixCoeff_eq`: a map is reindexing along `e` exactly when
  it has the matrix of `e.symm`.
* `ContinuousLinearMap.exists_eq_congrLeft`: over a normed ring, a map whose matrix has entries `0`
  or `1`, with exactly one `1` in each row and each column, is a reindexing.
* `ContinuousLinearMap.exists_eq_congrLeft_iff`: over a nonzero normed ring, these are exactly the
  matrices of the reindexings.
-/

public section

open ZeroAtInftyContinuousMap
open scoped ZeroAtInfty

variable {I J R : Type*} [TopologicalSpace I] [TopologicalSpace J] [DiscreteTopology J]
  [DecidableEq J]

namespace ZeroAtInftyContinuousMap

variable [SeminormedRing R]

/-- The matrix of reindexing along `e : J ≃ₜ I` has the entry `1` in row `i` and column `j` when
`i = e j`, and `0` otherwise. -/
@[simp]
theorem matrixCoeff_congrLeft_apply [DecidableEq I] (e : J ≃ₜ I) (i : I) (j : J) :
    (congrLeft R R e : C₀(J, R) →L[R] C₀(I, R)).matrixCoeff i j =
      if i = e j then 1 else 0 := by
  have := e.discreteTopology
  simp [ContinuousLinearMap.matrixCoeff_apply, single_apply]

/-- **The matrix of a reindexing.** Reindexing along `e : J ≃ₜ I`, `f ↦ f ∘ e.symm`, has the
matrix `e.toEquiv.symm.toPEquiv.toMatrix` of the inverse bijection: its column `j` is the
coordinate vector at `e j`. -/
theorem matrixCoeff_congrLeft (e : J ≃ₜ I) :
    (congrLeft R R e : C₀(J, R) →L[R] C₀(I, R)).matrixCoeff =
      e.toEquiv.symm.toPEquiv.toMatrix := by
  classical
  ext i j
  simp [PEquiv.toMatrix_apply, Homeomorph.symm_apply_eq]

/-- The inverse of reindexing along `e` has the transposed matrix. -/
theorem matrixCoeff_congrLeft_symm [DiscreteTopology I] [DecidableEq I] (e : J ≃ₜ I) :
    (congrLeft R R e.symm : C₀(I, R) →L[R] C₀(J, R)).matrixCoeff =
      ((congrLeft R R e : C₀(J, R) →L[R] C₀(I, R)).matrixCoeff).transpose := by
  ext j i
  simp [Homeomorph.eq_symm_apply, eq_comm]

end ZeroAtInftyContinuousMap

namespace ContinuousLinearMap

variable [NormedRing R]

/-- A continuous linear map is reindexing along `e : J ≃ₜ I` exactly when its matrix is the matrix
`e.toEquiv.symm.toPEquiv.toMatrix` of the inverse bijection. -/
theorem eq_congrLeft_iff_matrixCoeff_eq (u : C₀(J, R) →L[R] C₀(I, R)) (e : J ≃ₜ I) :
    u = (congrLeft R R e : C₀(J, R) →L[R] C₀(I, R)) ↔
      u.matrixCoeff = e.toEquiv.symm.toPEquiv.toMatrix := by
  rw [← ZeroAtInftyContinuousMap.matrixCoeff_congrLeft]
  exact matrixCoeff_inj.symm

/-- The output index type of a map whose matrix has entries `0` or `1`, with exactly one entry `1`
in each row and in each column, is discrete: the singleton of `i` is the support of the image of
the coordinate vector of the column whose entry `1` lies in row `i`. -/
private theorem discreteTopology_of_matrixCoeff (u : C₀(J, R) →L[R] C₀(I, R))
    (h01 : ∀ i j, u.matrixCoeff i j = 0 ∨ u.matrixCoeff i j = 1)
    (hrow : ∀ i, ∃! j, u.matrixCoeff i j = 1) (hcol : ∀ j, ∃! i, u.matrixCoeff i j = 1) :
    DiscreteTopology I := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · -- Over the zero ring every entry is `1`, so a column with an entry `1` in two rows forces
    -- the rows to agree.
    have : Subsingleton I := ⟨fun i i' ↦ by
      obtain ⟨j, -, -⟩ := hrow i
      exact (hcol j).unique (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
    infer_instance
  · refine discreteTopology_iff_isOpen_singleton.2 fun i ↦ ?_
    obtain ⟨j, hj, -⟩ := hrow i
    have hset : ({i} : Set I) = u (ZeroAtInftyContinuousMap.single j 1) ⁻¹' {0}ᶜ := by
      ext i'
      rw [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_compl_singleton_iff,
        ← matrixCoeff_apply]
      refine ⟨?_, fun h ↦ (hcol j).unique ((h01 i' j).resolve_left h) hj⟩
      rintro rfl
      rw [hj]
      exact one_ne_zero
    rw [hset]
    exact isOpen_compl_singleton.preimage (u (ZeroAtInftyContinuousMap.single j 1)).continuous

/-- **Reindexings from their matrices.** A continuous linear map whose matrix has entries `0` or
`1`, with exactly one entry `1` in each row and in each column, is reindexing along a bijection of
the index types. -/
theorem exists_eq_congrLeft (u : C₀(J, R) →L[R] C₀(I, R))
    (h01 : ∀ i j, u.matrixCoeff i j = 0 ∨ u.matrixCoeff i j = 1)
    (hrow : ∀ i, ∃! j, u.matrixCoeff i j = 1) (hcol : ∀ j, ∃! i, u.matrixCoeff i j = 1) :
    ∃ e : J ≃ₜ I, u = (congrLeft R R e : C₀(J, R) →L[R] C₀(I, R)) := by
  have := discreteTopology_of_matrixCoeff u h01 hrow hcol
  obtain ⟨σ, hσ⟩ := Matrix.exists_toMatrix_toPEquiv_eq h01 hrow hcol
  exact ⟨σ.symm.toHomeomorphOfDiscrete, (u.eq_congrLeft_iff_matrixCoeff_eq _).2 hσ.symm⟩

/-- **Matrices of reindexings.** Over a nonzero ring, a continuous linear map between model spaces
is reindexing along a bijection of the index types exactly when its matrix has entries `0` or `1`,
with exactly one entry `1` in each row and in each column. -/
theorem exists_eq_congrLeft_iff [Nontrivial R] (u : C₀(J, R) →L[R] C₀(I, R)) :
    (∃ e : J ≃ₜ I, u = (congrLeft R R e : C₀(J, R) →L[R] C₀(I, R))) ↔
      (∀ i j, u.matrixCoeff i j = 0 ∨ u.matrixCoeff i j = 1) ∧
        (∀ i, ∃! j, u.matrixCoeff i j = 1) ∧ ∀ j, ∃! i, u.matrixCoeff i j = 1 := by
  refine ⟨?_, fun ⟨h01, hrow, hcol⟩ ↦ u.exists_eq_congrLeft h01 hrow hcol⟩
  rintro ⟨e, rfl⟩
  rw [ZeroAtInftyContinuousMap.matrixCoeff_congrLeft]
  exact Matrix.exists_toMatrix_toPEquiv_eq_iff.1 ⟨_, rfl⟩

end ContinuousLinearMap
