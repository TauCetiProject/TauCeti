/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.LinearAlgebra.Matrix.MulVec.Bijective

/-!
# Coefficient matrices of matrices of power series

A matrix `M` over `R⟦X⟧` is determined by its coefficient matrices `M.map (coeff k)`, and those of
a product are given by the Cauchy product. Matrix equations over `R⟦X⟧` can therefore be solved
coefficient by coefficient. Assembling the resulting sequence of coefficient matrices gives
a solution over `R⟦X⟧`.

A square matrix over `R⟦X⟧` is invertible exactly when its matrix of constant
coefficients is, and
`PowerSeries.glOfMapConstantCoeff` packages such a matrix as an element of `GL n R⟦X⟧`. The same
holds for rectangular matrices, read as maps between the modules `n → R⟦X⟧` and `m → R⟦X⟧`
of completed chains: such a map is bijective exactly when its reduction modulo `X` is.

## Main results

* `PowerSeries.map_coeff_matrixOfCoefficients`: taking coefficients recovers the input matrices.
* `PowerSeries.matrix_ext`: two matrices of power series with the same coefficient matrices are
  equal.
* `PowerSeries.map_coeff_matrix_mul`: the coefficients of a product of matrices of power series.
* `PowerSeries.finite_of_map_coeff_mul_eq_one`: over a semiring with the strong rank
  condition, an identity coefficient in a product through a finite index type forces the outer
  index type to be finite.
* `PowerSeries.isUnit_matrix_iff_isUnit_map_constantCoeff`: a square matrix of power series is
  invertible exactly when its matrix of constant coefficients is.
* `PowerSeries.mulVec_bijective_iff_mulVec_map_constantCoeff_bijective`: a rectangular matrix of
  power series acts bijectively exactly when its matrix of constant coefficients does.

## Main definitions

* `PowerSeries.matrixOfCoefficients`: assemble a matrix of power series from coefficient matrices.
* `PowerSeries.glOfMapConstantCoeff`: a matrix of power series with invertible matrix of constant
  coefficients, as an element of `GL n R⟦X⟧`.
-/

public section

namespace PowerSeries

open Finset Matrix

variable {R : Type*} {l m n : Type*} [Semiring R]

/-- Two matrices of power series are equal if all their coefficient matrices are. -/
theorem matrix_ext {M N : Matrix m n R⟦X⟧} (h : ∀ k, M.map (coeff k) = N.map (coeff k)) :
    M = N := by
  ext i j k
  exact congrFun (congrFun (h k) i) j

/-- Assemble a matrix of power series from its coefficient matrices. -/
def matrixOfCoefficients (M : ℕ → Matrix m n R) : Matrix m n R⟦X⟧ :=
  Matrix.of fun i j ↦ mk fun k ↦ M k i j

omit [Semiring R] in
/-- Each entry is the series assembled from the corresponding entries of the coefficients. -/
@[simp]
theorem matrixOfCoefficients_apply (M : ℕ → Matrix m n R) (i : m) (j : n) :
    matrixOfCoefficients M i j = mk (fun k ↦ M k i j) :=
  (rfl)

/-- The `k`-th coefficient matrix of the matrix assembled from `M` is `M k`. -/
@[simp]
theorem map_coeff_matrixOfCoefficients (M : ℕ → Matrix m n R) (k : ℕ) :
    (matrixOfCoefficients M).map (coeff k) = M k := by
  ext i j
  simp

/-- The constant term of an assembled matrix is its zeroth coefficient. -/
@[simp]
theorem map_constantCoeff_matrixOfCoefficients (M : ℕ → Matrix m n R) :
    (matrixOfCoefficients M).map constantCoeff = M 0 := by
  ext i j
  simp

/-- Reassembling the coefficient matrices recovers the original matrix. -/
@[simp]
theorem matrixOfCoefficients_map_coeff (M : Matrix m n R⟦X⟧) :
    matrixOfCoefficients (fun k ↦ M.map (coeff k)) = M :=
  matrix_ext fun k ↦ map_coeff_matrixOfCoefficients _ k

/-- The `k`-th coefficient matrix of a product of matrices of power series is the Cauchy product
`∑_{i + j = k} Mᵢ Nⱼ` of the coefficient matrices. -/
theorem map_coeff_matrix_mul [Fintype m] (M : Matrix l m R⟦X⟧) (N : Matrix m n R⟦X⟧) (k : ℕ) :
    (M * N).map (coeff k) = ∑ p ∈ antidiagonal k, M.map (coeff p.1) * N.map (coeff p.2) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, coeff_mul, Matrix.sum_apply]
  exact Finset.sum_comm

/-- Over a semiring with the strong rank condition, if one coefficient of a product
through a finite index type is the identity, the outer index type is finite. -/
theorem finite_of_map_coeff_mul_eq_one [StrongRankCondition R]
    [DecidableEq m] [Fintype n]
    {A : Matrix m n R⟦X⟧} {B : Matrix n m R⟦X⟧} {d : ℕ}
    (h : (A * B).map (coeff d) = 1) : Finite m := by
  let v : ↥(Finset.antidiagonal d) × n → m → R :=
    fun p j ↦ coeff p.1.val.2 (B p.2 j)
  apply (Pi.linearIndependent_single_one m R).finite_of_le_span_finite _ (Set.range v)
  rintro _ ⟨i, rfl⟩
  have he : Pi.single i (1 : R) =
      ∑ p : ↥(Finset.antidiagonal d), ∑ l : n, coeff p.val.1 (A i l) • v (p, l) := by
    funext j
    rw [map_coeff_matrix_mul] at h
    have hij := congrArg (fun M ↦ M i j) h
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at hij
    rw [← Finset.sum_attach] at hij
    simpa [Pi.single_apply, v, Finset.sum_apply, eq_comm] using hij.symm
  dsimp only
  rw [he]
  exact Submodule.sum_mem _ fun p _ ↦ Submodule.sum_mem _ fun l _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (p, l)))

/-- A square matrix of power series is invertible exactly when its matrix of constant coefficients
is invertible. -/
theorem isUnit_matrix_iff_isUnit_map_constantCoeff {R : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] {M : Matrix n n R⟦X⟧} : IsUnit M ↔ IsUnit (M.map constantCoeff) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_constantCoeff, RingHom.map_det,
    RingHom.mapMatrix_apply, ← Matrix.isUnit_iff_isUnit_det]

/-- **A rectangular matrix of power series acts bijectively exactly when its matrix of constant
coefficients does.** This is Nakayama's lemma for the finite free `R⟦X⟧`-modules `n → R⟦X⟧` and
`m → R⟦X⟧`: a map between them is bijective exactly when its reduction modulo `X` is. -/
theorem mulVec_bijective_iff_mulVec_map_constantCoeff_bijective {R : Type*} [CommRing R]
    [Finite m] [Fintype n] {M : Matrix m n R⟦X⟧} :
    Function.Bijective M.mulVec ↔ Function.Bijective (M.map constantCoeff).mulVec := by
  classical
  cases nonempty_fintype m
  refine ⟨Matrix.mulVec_map_bijective constantCoeff, fun h => ?_⟩
  -- Lift a two-sided inverse of the reduction to constant power series: both products of `M`
  -- with the lift reduce to the identity, so they are invertible.
  obtain ⟨N, hMN, hNM⟩ := Matrix.mulVec_bijective_iff_exists_mul_eq_one_and_mul_eq_one.mp h
  have hN : (N.map C).map constantCoeff = N := by
    ext i j
    simp
  refine Matrix.mulVec_bijective_of_isUnit_mul_of_isUnit_mul (N := N.map C) ?_ ?_
  · rw [isUnit_matrix_iff_isUnit_map_constantCoeff, Matrix.map_mul, hN, hMN]
    exact isUnit_one
  · rw [isUnit_matrix_iff_isUnit_map_constantCoeff, Matrix.map_mul, hN, hNM]
    exact isUnit_one

/-- A square matrix of power series whose matrix of constant coefficients is invertible, as an
element of `GL n R⟦X⟧`. -/
noncomputable def glOfMapConstantCoeff {R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (M : Matrix n n R⟦X⟧) (hM : IsUnit (M.map constantCoeff)) : GL n R⟦X⟧ :=
  (isUnit_matrix_iff_isUnit_map_constantCoeff.2 hM).unit

/-- The underlying matrix of `glOfMapConstantCoeff M hM` is `M`. -/
@[simp]
theorem coe_glOfMapConstantCoeff {R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (M : Matrix n n R⟦X⟧) (hM : IsUnit (M.map constantCoeff)) :
    (glOfMapConstantCoeff M hM : Matrix n n R⟦X⟧) = M :=
  IsUnit.unit_spec _

end PowerSeries
