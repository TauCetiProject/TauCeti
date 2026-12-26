/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.AlgebraicSet
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Translations of algebraic sets in matrix coordinates

For a representation `ρ`, each entry of `ρ (a * x * b)` is a linear combination of
entries of `ρ x`. Thus the preimage of an algebraic set under a two-sided translation
is algebraic in the same coordinates. The representation need not be faithful.
-/

public section

open MvPolynomial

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

/-- Matrix coordinates of a faithful representation distinguish group elements. -/
theorem matrixCoordinates_injective [Semiring R] {ρ : G →* Matrix.GeneralLinearGroup ι R}
    (hi : Function.Injective ρ) : Function.Injective (matrixCoordinates ρ) := by
  intro a b h
  apply hi
  apply Units.ext
  exact Matrix.ext fun i j ↦ congrFun h (i, j)

/-- Two-sided translations preserve algebraicity in matrix coordinates. -/
theorem hasAlgebraicTranslates_matrixCoordinates [CommSemiring R]
    (ρ : G →* Matrix.GeneralLinearGroup ι R) :
    HasAlgebraicTranslates (matrixCoordinates ρ) := by
  apply hasAlgebraicTranslates_iff.mpr
  intro S hS a b
  apply hS.preimage
  rintro ⟨i, j⟩
  refine ⟨∑ k, (∑ l, C ((ρ a).val i l) * X (l, k)) * C ((ρ b).val k j), fun y ↦ ?_⟩
  simp [Matrix.mul_apply]

end TauCeti
