/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Rescale
public import TauCeti.RingTheory.HahnSeries.CoeffIdeal
import TauCeti.LinearAlgebra.Matrix.IdealEntries
import TauCeti.RingTheory.Jacobson.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Constant coefficients of Laurent matrices

Taking the coefficient of degree zero commutes with dilation and with multiplication
on either side by a constant matrix. Together with the dilation difference it determines
a matrix under the nonresonance hypothesis.

`CoeffsIn I` means that each entry belongs to the Hahn series ideal `coeffIdeal I`.
A perturbation with coefficients in a nilpotent ideal preserves invertibility.
Two perturbations with coefficients in a square-zero ideal multiply to zero.
-/

public section

open scoped LaurentSeries
open HahnSeries TauCeti.LaurentSeries

namespace TauCeti.LaurentSeries
open Matrix

section
variable {R : Type*} {m n l : Type*}
section
variable [AddMonoid R]

/-- The matrix of coefficients in degree zero. -/
def matrixConstantCoeff : Matrix m n R⸨X⸩ →+ Matrix m n R :=
  (HahnSeries.coeff.addMonoidHom 0).mapMatrix

@[simp] theorem matrixConstantCoeff_apply (F : Matrix m n R⸨X⸩) (i : m) (j : n) :
    matrixConstantCoeff F i j = (F i j).coeff 0 := by simp [matrixConstantCoeff]

@[simp] theorem matrixConstantCoeff_one [One R] [DecidableEq n] :
    matrixConstantCoeff (1 : Matrix n n R⸨X⸩) = 1 := by
  rw [matrixConstantCoeff, AddMonoidHom.mapMatrix_apply]
  exact Matrix.map_one (HahnSeries.coeff.addMonoidHom (0 : ℤ) : R⸨X⸩ →+ R)
    (map_zero _) (by simp)

end

@[simp] theorem matrixConstantCoeff_smul [Semiring R] (c : R) (F : Matrix m n R⸨X⸩) :
    matrixConstantCoeff (c • F) = c • matrixConstantCoeff F := by
  ext i j
  simp [HahnSeries.coeff_smul]

section
variable [NonAssocSemiring R]

@[simp] theorem matrixConstantCoeff_map_C (U : Matrix m n R) :
    matrixConstantCoeff (U.map (C (Γ := ℤ))) = U := by
  ext i j
  simp [C_apply]

@[simp] theorem matrixConstantCoeff_mul_map_C [Fintype n] (E : Matrix m n R⸨X⸩) (U : Matrix n l R) :
    matrixConstantCoeff (E * U.map C) = matrixConstantCoeff E * U := by
  ext i j
  simp only [matrixConstantCoeff_apply, Matrix.mul_apply, Matrix.map_apply, coeff_sum,
    C_apply, coeff_mul_single_zero]

@[simp] theorem matrixConstantCoeff_map_C_mul [Fintype n] (U : Matrix m n R) (F : Matrix n l R⸨X⸩) :
    matrixConstantCoeff (U.map C * F) = U * matrixConstantCoeff F := by
  ext i j
  simp only [matrixConstantCoeff_apply, Matrix.mul_apply, Matrix.map_apply, coeff_sum,
    C_apply, coeff_single_zero_mul]

end

variable [CommSemiring R]

@[simp] theorem matrixConstantCoeff_map_rescale (E : Matrix m n R⸨X⸩) (q : Rˣ) :
    matrixConstantCoeff (E.map (rescale q)) = matrixConstantCoeff E := by
  ext i j
  simp [coeff_rescale]

-- Simplify the constant matrix before Matrix.map_map combines the two maps.
@[simp high] theorem map_rescale_map_C (U : Matrix m n R) (q : Rˣ) :
    (U.map C).map (rescale q) = U.map C := by
  ext i j : 1
  simp only [Matrix.map_apply, rescale_C]
end

variable {R : Type*} [CommRing R] {m n : Type*} {q : Rˣ}

/-- Equal constant terms and equal dilation differences determine a Laurent matrix. -/
theorem eq_of_map_rescale_sub_eq
    (hq : ∀ k : ℤ, k ≠ 0 → IsLeftRegular ((↑(q ^ k) : R) - 1))
    (G H : Matrix m n R⸨X⸩) (h : matrixConstantCoeff G = matrixConstantCoeff H)
    (e : G.map (rescale q) - G = H.map (rescale q) - H) : G = H := by
  ext i j : 1
  apply eq_of_rescale_sub_eq hq
  · simpa only [matrixConstantCoeff_apply] using congrArg (fun Z ↦ Z i j) h
  · simpa only [Matrix.sub_apply, Matrix.map_apply] using congrArg (fun Z ↦ Z i j) e

end TauCeti.LaurentSeries

namespace TauCeti.LaurentSeries
open Matrix
variable {R : Type*} [CommRing R] {I : Ideal R} {q : Rˣ} {m n l : Type*}

/-- All coefficients of each matrix entry belong to the ideal. -/
def CoeffsIn (I : Ideal R) (E : Matrix m n R⸨X⸩) : Prop :=
  E ∈ ((coeffIdeal (Γ := ℤ) I).restrictScalars R).matrix

variable {E : Matrix m n R⸨X⸩} {F : Matrix n l R⸨X⸩}

/-- Membership in the matrix submodule is entrywise by definition. -/
theorem coeffsIn_iff_mem_coeffIdeal : CoeffsIn I E ↔ ∀ i j, E i j ∈ coeffIdeal I :=
  Iff.rfl

theorem coeffsIn_iff : CoeffsIn I E ↔ ∀ i j k, (E i j).coeff k ∈ I := by
  simp only [coeffsIn_iff_mem_coeffIdeal, mem_coeffIdeal_iff]

theorem CoeffsIn.smul (h : CoeffsIn I E) (c : R) : CoeffsIn I (c • E) :=
  ((coeffIdeal (Γ := ℤ) I).restrictScalars R).matrix.smul_mem c h

theorem CoeffsIn.mono {J : Ideal R} (h : CoeffsIn I E) (hIJ : I ≤ J) : CoeffsIn J E :=
  coeffsIn_iff_mem_coeffIdeal.mpr fun i j ↦
    coeffIdeal_mono hIJ (coeffsIn_iff_mem_coeffIdeal.mp h i j)

@[simp] theorem CoeffsIn.zero : CoeffsIn I (0 : Matrix m n R⸨X⸩) :=
  ((coeffIdeal (Γ := ℤ) I).restrictScalars R).matrix.zero_mem

theorem CoeffsIn.neg (h : CoeffsIn I E) : CoeffsIn I (-E) :=
  ((coeffIdeal (Γ := ℤ) I).restrictScalars R).matrix.neg_mem h

theorem CoeffsIn.add {Y : Matrix m n R⸨X⸩} (h : CoeffsIn I E) (g : CoeffsIn I Y) :
    CoeffsIn I (E + Y) :=
  ((coeffIdeal (Γ := ℤ) I).restrictScalars R).matrix.add_mem h g

theorem CoeffsIn.sub {Y : Matrix m n R⸨X⸩} (h : CoeffsIn I E) (g : CoeffsIn I Y) :
    CoeffsIn I (E - Y) :=
  ((coeffIdeal (Γ := ℤ) I).restrictScalars R).matrix.sub_mem h g

theorem CoeffsIn.matrixConstantCoeff_mem (h : CoeffsIn I E) (i : m) (j : n) :
    matrixConstantCoeff E i j ∈ I := by
  rw [matrixConstantCoeff_apply]
  exact coeffsIn_iff.mp h i j 0

@[simp] theorem coeffsIn_map_C_iff {U : Matrix m n R} :
    CoeffsIn I (U.map (C (Γ := ℤ))) ↔ ∀ i j, U i j ∈ I := by
  simp only [coeffsIn_iff_mem_coeffIdeal, Matrix.map_apply, C_apply, single_mem_coeffIdeal_iff]

theorem CoeffsIn.map_C_matrixConstantCoeff (h : CoeffsIn I E) :
    CoeffsIn I ((matrixConstantCoeff E).map C) :=
  coeffsIn_map_C_iff.mpr h.matrixConstantCoeff_mem

@[simp] theorem coeffsIn_top (E : Matrix m n R⸨X⸩) : CoeffsIn ⊤ E := by
  simp [coeffsIn_iff_mem_coeffIdeal, coeffIdeal_top]

@[simp] theorem coeffsIn_bot_iff : CoeffsIn ⊥ E ↔ E = 0 := by
  simp only [coeffsIn_iff_mem_coeffIdeal, coeffIdeal_bot, Ideal.mem_bot, ← Matrix.ext_iff,
    Matrix.zero_apply]

/-- Two matrices with coefficients in a square-zero ideal multiply to zero. -/
theorem CoeffsIn.mul_eq_zero [Fintype n]
    (h : CoeffsIn I E) (g : CoeffsIn I F) (hI : I ^ 2 = ⊥) :
    E * F = 0 := by
  exact Matrix.mul_eq_zero_of_mul_eq_bot (coeffIdeal_mul_eq_bot (by rwa [← sq]))
    (coeffsIn_iff_mem_coeffIdeal.mp h) (coeffsIn_iff_mem_coeffIdeal.mp g)

theorem CoeffsIn.mul_right [Fintype n] (h : CoeffsIn I E) (F : Matrix n l R⸨X⸩) :
    CoeffsIn I (E * F) := by
  apply coeffsIn_iff_mem_coeffIdeal.mpr
  exact Matrix.mul_apply_mem_right (coeffsIn_iff_mem_coeffIdeal.mp h) F

theorem CoeffsIn.mul_left [Fintype n] (h : CoeffsIn I F) (E : Matrix m n R⸨X⸩) :
    CoeffsIn I (E * F) := by
  apply coeffsIn_iff_mem_coeffIdeal.mpr
  exact Matrix.mul_apply_mem_left (coeffsIn_iff_mem_coeffIdeal.mp h) E

section
variable [Fintype n] [DecidableEq n] {A G : Matrix n n R⸨X⸩}

/-- A Laurent matrix with coefficients in a nilpotent ideal is nilpotent. -/
theorem CoeffsIn.isNilpotent (ha : CoeffsIn I A) (hI : IsNilpotent I) : IsNilpotent A := by
  exact Matrix.isNilpotent_of_forall_apply_mem (isNilpotent_coeffIdeal hI)
    (coeffsIn_iff_mem_coeffIdeal.mp ha)

/-- Adding a matrix with coefficients in a nilpotent ideal preserves and reflects invertibility. -/
theorem CoeffsIn.isUnit_add_iff (ha : CoeffsIn I A) (hI : IsNilpotent I) :
    IsUnit (G + A) ↔ IsUnit G :=
  Ring.isUnit_add_iff_of_mem_jacobson (Ring.mem_jacobson_of_forall_isNilpotent_mul
    fun y ↦ (ha.mul_left y).isNilpotent hI)

end

theorem CoeffsIn.map_rescale (h : CoeffsIn I E) (q : Rˣ) : CoeffsIn I (E.map (rescale q)) := by
  rw [coeffsIn_iff]
  intro i j k
  rw [Matrix.map_apply, coeff_rescale]
  exact I.mul_mem_left _ (coeffsIn_iff.mp h i j k)

/-- A matrix invariant modulo the ideal is constant modulo the ideal under nonresonance. -/
theorem CoeffsIn.sub_map_C_matrixConstantCoeff_of_map_rescale_sub
    (hq : ∀ k : ℤ, k ≠ 0 → ∀ x : R, ((↑(q ^ k) : R) - 1) * x ∈ I → x ∈ I)
    (h : CoeffsIn I (E.map (rescale q) - E)) :
    CoeffsIn I (E - (matrixConstantCoeff E).map (C (Γ := ℤ))) := by
  rw [coeffsIn_iff]
  intro i j k
  rw [Matrix.sub_apply, coeff_sub, Matrix.map_apply, C_apply, coeff_single]
  by_cases hk : k = 0
  · subst k
    simp
  rw [ite_eq_right hk, sub_zero]
  have hh := coeffsIn_iff.mp h i j k
  rw [Matrix.sub_apply, coeff_sub, Matrix.map_apply, coeff_rescale, ← sub_one_mul] at hh
  exact hq k hk _ hh

end TauCeti.LaurentSeries
