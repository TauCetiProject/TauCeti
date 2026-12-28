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
entries of `ρ x`. Left, right and two-sided translations therefore preserve
`polynomialsDegLEVia (matrixCoordinates ρ) d`. It follows that the preimage of an
algebraic set under a two-sided translation is algebraic in the same coordinates.
The representation need not be faithful.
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

/-- A matrix coordinate evaluates to the entry at the given row and column. -/
@[simp] theorem matrixCoordinates_apply [Semiring R] (ρ : G →* Matrix.GeneralLinearGroup ι R)
    (g : G) (i j : ι) : matrixCoordinates ρ g (i, j) = (ρ g).val i j := (rfl)

/-- Each matrix coordinate of a product is a sum of products of entries. -/
theorem matrixCoordinates_mul_apply [Semiring R] (ρ : G →* Matrix.GeneralLinearGroup ι R)
    (g h : G) (i j : ι) :
    matrixCoordinates ρ (g * h) (i, j) =
      ∑ k, matrixCoordinates ρ g (i, k) * matrixCoordinates ρ h (k, j) := by
  simp only [matrixCoordinates_apply, map_mul, Units.val_mul, Matrix.mul_apply]

section

variable {𝕜 : Type*} [CommSemiring 𝕜] {ρ : G →* Matrix.GeneralLinearGroup ι 𝕜}
  {d : ℕ} {f : G → 𝕜}

/-- Two-sided translation preserves the degree bound in matrix coordinates. -/
theorem translate_mem_polynomialsDegLEVia
    (hf : f ∈ polynomialsDegLEVia (matrixCoordinates ρ) d) (a b : G) :
    (fun g ↦ f (a * g * b)) ∈ polynomialsDegLEVia (matrixCoordinates ρ) d := by
  rw [← Nat.mul_one d]
  apply comp_mem_polynomialsDegLEVia (e := 1) hf (fun g ↦ a * g * b)
  rintro ⟨i, j⟩
  have hscale (r : 𝕜) {φ : G → 𝕜} (hφ : φ ∈ polynomialsDegLEVia (matrixCoordinates ρ) 1) :
      (fun g ↦ r * φ g) ∈ polynomialsDegLEVia (matrixCoordinates ρ) 1 := by
    simpa only [Pi.smul_def, smul_eq_mul] using
      (polynomialsDegLEVia (matrixCoordinates ρ) 1).smul_mem r hφ
  simp only [matrixCoordinates_mul_apply, mul_comm _ (matrixCoordinates ρ b _)]
  refine sum_mem_polynomialsDegLEVia _ fun k _ ↦ ?_
  refine hscale (matrixCoordinates ρ b (k, j)) ?_
  refine sum_mem_polynomialsDegLEVia _ fun l _ ↦ ?_
  exact hscale (matrixCoordinates ρ a (i, l))
    (coord_mem_polynomialsDegLEVia (c := matrixCoordinates ρ) (l, k))

end

section

variable {H 𝕜 : Type*} [MulOneClass H] [CommSemiring 𝕜]
  {ρ : H →* Matrix.GeneralLinearGroup ι 𝕜} {d : ℕ} {f : H → 𝕜}

/-- Left translation preserves the degree bound in matrix coordinates. -/
theorem leftTranslate_mem_polynomialsDegLEVia
    (hf : f ∈ polynomialsDegLEVia (matrixCoordinates ρ) d) (a : H) :
    (fun g ↦ f (a * g)) ∈ polynomialsDegLEVia (matrixCoordinates ρ) d := by
  simpa only [mul_one] using translate_mem_polynomialsDegLEVia hf a 1

/-- Right translation preserves the degree bound in matrix coordinates. -/
theorem rightTranslate_mem_polynomialsDegLEVia
    (hf : f ∈ polynomialsDegLEVia (matrixCoordinates ρ) d) (b : H) :
    (fun g ↦ f (g * b)) ∈ polynomialsDegLEVia (matrixCoordinates ρ) d := by
  simpa only [one_mul] using translate_mem_polynomialsDegLEVia hf 1 b

end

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
