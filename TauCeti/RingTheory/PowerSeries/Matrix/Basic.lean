/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.LinearAlgebra.Matrix.MulVec.Bijective

/-!
# Coefficient matrices of matrices of power series

A matrix `M` over `R⟦X⟧` is determined by its coefficient matrices `M.map (coeff k)`, and those of
a product are given by the Cauchy product. Matrix equations over `R⟦X⟧` can therefore be solved
coefficient by coefficient; these two facts are the common setup for such recursions. A square
matrix over `R⟦X⟧` is invertible exactly when its matrix of constant coefficients is, and
`PowerSeries.glOfMapConstantCoeff` packages such a matrix as an element of `GL n R⟦X⟧`. The same
holds for rectangular matrices, read as maps between the modules `n → R⟦X⟧` and `m → R⟦X⟧`
of completed chains: such a map is bijective exactly when its reduction modulo `X` is.

## Main results

* `PowerSeries.matrix_ext`: two matrices of power series with the same coefficient matrices are
  equal.
* `PowerSeries.map_coeff_matrix_mul`: the coefficients of a product of matrices of power series.
* `PowerSeries.isUnit_matrix_iff_isUnit_map_constantCoeff`: a square matrix of power series is
  invertible exactly when its matrix of constant coefficients is.
* `PowerSeries.mulVec_bijective_iff_mulVec_map_constantCoeff_bijective`: a rectangular matrix of
  power series acts bijectively exactly when its matrix of constant coefficients does.

## Main definitions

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

/-- The `k`-th coefficient matrix of a product of matrices of power series is the Cauchy product
`∑_{i + j = k} Mᵢ Nⱼ` of the coefficient matrices. -/
theorem map_coeff_matrix_mul [Fintype m] (M : Matrix l m R⟦X⟧) (N : Matrix m n R⟦X⟧) (k : ℕ) :
    (M * N).map (coeff k) = ∑ p ∈ antidiagonal k, M.map (coeff p.1) * N.map (coeff p.2) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, coeff_mul, Matrix.sum_apply]
  exact Finset.sum_comm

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
