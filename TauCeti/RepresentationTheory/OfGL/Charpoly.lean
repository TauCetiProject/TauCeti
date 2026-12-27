/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import TauCeti.RepresentationTheory.OfGL

/-!
# Invertibility and characteristic polynomials of matrix representations

For a homomorphism `ρ : Γ →* GL_n(A)`, the operators of the linear representation
`Representation.ofGL ρ` are invertible (`Representation.isUnit_ofGL_apply`), even if `Γ` is only a
monoid, and have the characteristic polynomials of the matrices `ρ g`
(`Representation.charpoly_ofGL_apply`).
-/

public section

open Matrix

open scoped MatrixGroups

namespace Representation

variable {Γ n A : Type*} [Monoid Γ] [Fintype n] [DecidableEq n]

/-- Every operator of the representation of a homomorphism into `GL_n(A)` is invertible. -/
theorem isUnit_ofGL_apply [CommSemiring A] (ρ : Γ →* GL n A) (g : Γ) : IsUnit (ofGL ρ g) := by
  rw [ofGL_apply]
  exact (Units.isUnit (ρ g)).map (toLinAlgEquiv' (R := A) (n := n))

/-- The characteristic polynomial of `g` in the representation of `ρ : Γ →* GL_n(A)` is that of the
matrix `ρ g`. -/
theorem charpoly_ofGL_apply [CommRing A] (ρ : Γ →* GL n A) (g : Γ) :
    (ofGL ρ g).charpoly = (ρ g : Matrix n n A).charpoly := by
  rw [ofGL_apply, toLin'_apply', charpoly_mulVecLin]

end Representation
