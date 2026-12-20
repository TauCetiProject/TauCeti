/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.AlgebraicSet
public import TauCeti.RingTheory.MvPolynomial.Evaluation.BoundedDegree
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Translations of algebraic sets in matrix coordinates

For a representation `ρ`, each entry of `ρ (a * x * b)` is a linear combination of
entries of `ρ x`. Thus the preimage of an algebraic set under a two-sided translation
is algebraic in the same coordinates. The representation need not be faithful.
-/

public section

namespace TauCeti

variable {G ι R : Type*}

variable [MulOne G] [Fintype ι] [DecidableEq ι]

/-- The matrix entries of a representation, indexed by row and column. -/
def matrixCoordinates [Semiring R] (ρ : G →* Matrix.GeneralLinearGroup ι R)
    (g : G) : ι × ι → R :=
  Function.uncurry (ρ g : Matrix ι ι R)

/-- The coordinate map lists all entries of the matrix of `g`. -/
theorem matrixCoordinates_def [Semiring R] (ρ : G →* Matrix.GeneralLinearGroup ι R)
    (g : G) : matrixCoordinates ρ g = Function.uncurry (ρ g).val := (rfl)

section

variable {𝕜 : Type*} [CommSemiring 𝕜] {ρ : G →* Matrix.GeneralLinearGroup ι 𝕜}
  {d : ℕ} {f : G → 𝕜}

/-- Each matrix coordinate of a product is a sum of products of entries. -/
theorem matrixCoordinates_mul_apply (ρ : G →* Matrix.GeneralLinearGroup ι 𝕜) (g h : G) (i j : ι) :
    matrixCoordinates ρ (g * h) (i, j) =
      ∑ k, matrixCoordinates ρ g (i, k) * matrixCoordinates ρ h (k, j) := by
  simp only [matrixCoordinates_def, Function.uncurry, map_mul, Units.val_mul,
    Matrix.mul_apply]

/-- Two-sided translation preserves the degree bound in matrix coordinates. -/
theorem translate_mem_polynomialsDegLEVia
    (hf : f ∈ polynomialsDegLEVia (matrixCoordinates ρ) d) (a b : G) :
    (fun g ↦ f (a * g * b)) ∈ polynomialsDegLEVia (matrixCoordinates ρ) d := by
  rw [← Nat.mul_one d]
  apply comp_mem_polynomialsDegLEVia (e := 1) hf (fun g ↦ a * g * b)
  rintro ⟨i, j⟩
  simp only [matrixCoordinates_mul_apply, mul_comm _ (matrixCoordinates ρ b _)]
  rw [← Finset.sum_fn]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  refine (polynomialsDegLEVia (matrixCoordinates ρ) 1).smul_mem (matrixCoordinates ρ b (k, j)) ?_
  rw [← Finset.sum_fn]
  refine Submodule.sum_mem _ fun l _ ↦ ?_
  refine (polynomialsDegLEVia (matrixCoordinates ρ) 1).smul_mem (matrixCoordinates ρ a (i, l)) ?_
  exact coord_mem_polynomialsDegLEVia (c := matrixCoordinates ρ) (l, k)

end

/-- A matrix coordinate evaluates to the entry at the given row and column. -/
@[simp] theorem matrixCoordinates_apply [Semiring R] (ρ : G →* Matrix.GeneralLinearGroup ι R)
    (g : G) (i j : ι) : matrixCoordinates ρ g (i, j) = (ρ g).val i j := (rfl)

/-- Two-sided translations preserve algebraicity in matrix coordinates. -/
theorem hasAlgebraicTranslates_matrixCoordinates [CommSemiring R]
    (ρ : G →* Matrix.GeneralLinearGroup ι R) :
    HasAlgebraicTranslates (matrixCoordinates ρ) := by
  apply hasAlgebraicTranslates_iff.mpr
  intro S hS a b
  apply hS.preimage
  rintro ⟨i, j⟩
  obtain ⟨p, -, hp⟩ := mem_polynomialsDegLEVia_iff.mp
    (translate_mem_polynomialsDegLEVia
      (coord_mem_polynomialsDegLEVia (c := matrixCoordinates ρ) (i, j)) a b)
  exact ⟨p, hp⟩

end TauCeti
