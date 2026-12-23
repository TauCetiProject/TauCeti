/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Rescale
public import Mathlib.Data.Matrix.Mul

/-!
# Constant coefficients of Laurent matrices

Taking the coefficient of degree zero commutes with dilation and with multiplication
on either side by a constant matrix. Together with the dilation difference it determines
a matrix under the nonresonance hypothesis.
-/

public section

open scoped LaurentSeries
open HahnSeries TauCeti.LaurentSeries

namespace Matrix

variable {R : Type*} [CommRing R] {m n l : Type*} {q : Rˣ}

/-- The matrix of coefficients in degree zero. -/
def laurentCoeffZero : Matrix m n R⸨X⸩ →+ Matrix m n R :=
  (HahnSeries.coeff.addMonoidHom 0).mapMatrix

@[simp] theorem laurentCoeffZero_apply (F : Matrix m n R⸨X⸩) (i : m) (j : n) :
    laurentCoeffZero F i j = (F i j).coeff 0 := by simp [laurentCoeffZero]

@[simp] theorem laurentCoeffZero_one [DecidableEq n] :
    laurentCoeffZero (1 : Matrix n n R⸨X⸩) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

@[simp] theorem laurentCoeffZero_map_C (U : Matrix m n R) :
    laurentCoeffZero (U.map (C (Γ := ℤ))) = U := by
  ext i j
  simp [C_apply]

@[simp] theorem laurentCoeffZero_map_rescale (E : Matrix m n R⸨X⸩) (q : Rˣ) :
    laurentCoeffZero (E.map (rescale q)) = laurentCoeffZero E := by
  ext i j
  simp [coeff_rescale]

@[simp] theorem laurentCoeffZero_mul_map_C [Fintype n] (E : Matrix m n R⸨X⸩) (U : Matrix n l R) :
    laurentCoeffZero (E * U.map C) = laurentCoeffZero E * U := by
  ext i j
  simp [Matrix.mul_apply, coeff_sum, C_apply, coeff_mul_single]

@[simp] theorem laurentCoeffZero_map_C_mul [Fintype n] (U : Matrix m n R) (F : Matrix n l R⸨X⸩) :
    laurentCoeffZero (U.map C * F) = U * laurentCoeffZero F := by
  ext i j
  simp [Matrix.mul_apply, coeff_sum, C_apply]

-- Simplify the constant matrix before Matrix.map_map combines the two maps.
@[simp high] theorem map_rescale_map_C (U : Matrix m n R) (q : Rˣ) :
    (U.map C).map (rescale q) = U.map C := by
  ext i j : 1
  simp only [Matrix.map_apply, rescale_C]

/-- Equal constant terms and equal dilation differences determine a Laurent matrix. -/
theorem eq_of_map_rescale_sub_eq
    (hq : ∀ k : ℤ, k ≠ 0 → IsUnit ((↑(q ^ k) : R) - 1))
    (G H : Matrix m n R⸨X⸩) (h : laurentCoeffZero G = laurentCoeffZero H)
    (e : G.map (rescale q) - G = H.map (rescale q) - H) : G = H := by
  ext i j : 1
  apply eq_of_rescale_sub_eq hq
  · simpa only [laurentCoeffZero_apply] using congrArg (fun Z ↦ Z i j) h
  · simpa only [Matrix.sub_apply, Matrix.map_apply] using congrArg (fun Z ↦ Z i j) e

end Matrix
