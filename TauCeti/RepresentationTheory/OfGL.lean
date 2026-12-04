/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The representation of a homomorphism into `GL_n(A)`

A homomorphism `ρ : Γ →* GL_n(A)`, where `GL_n(A) = Matrix.GeneralLinearGroup n A`, defines the
linear representation `Representation.ofGL ρ` of `Γ` on `n → A`, in which `g` acts by the matrix
`ρ g`.

## Main definitions

* `Representation.ofMatrix r`: the linear representation on `n → A` of a homomorphism
  `r : Γ →* Matrix n n A`.
* `Representation.ofGL ρ`: the linear representation on `n → A` of a homomorphism
  `ρ : Γ →* GL_n(A)`.
* `Representation.ofGL_eq_ofMatrix`: `Representation.ofGL ρ` agrees with
  `Representation.ofMatrix ((Units.coeHom (Matrix n n A)).comp ρ)`.
* `Representation.ofGL_mapEquiv_toMatrix_asGroupHom`: converting an action on `n → A` to
  invertible matrices and back recovers the action.
* `Representation.coeHom_comp_toLin_eq_ofGL`: viewing `r : Γ →* GL_n(R)` as a representation via
  `Matrix.GeneralLinearGroup.toLin` agrees with `Representation.ofGL r`.
-/

public section

noncomputable section

open Matrix

namespace Representation

variable {Γ A : Type*} [Monoid Γ] [CommSemiring A] {n : Type*} [Fintype n] [DecidableEq n]

/-- The linear representation on `n → A` of a homomorphism `Γ →* Matrix n n A`, by matrix
multiplication. -/
def ofMatrix (r : Γ →* Matrix n n A) : Representation A Γ (n → A) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp r

@[simp]
theorem ofMatrix_apply (r : Γ →* Matrix n n A) (g : Γ) : ofMatrix r g = Matrix.toLin' (r g) :=
  (rfl)

/-- The linear representation on `n → A` of a homomorphism `Γ →* GL_n(A)`, by matrix
multiplication. -/
def ofGL (ρ : Γ →* GL n A) : Representation A Γ (n → A) :=
  (Matrix.toLinAlgEquiv'.toMonoidHom.comp (Units.coeHom (Matrix n n A))).comp ρ

@[simp]
theorem ofGL_apply (ρ : Γ →* GL n A) (g : Γ) : ofGL ρ g = Matrix.toLin' (ρ g : Matrix n n A) :=
  (rfl)

/-- `Representation.ofGL ρ` agrees with `Representation.ofMatrix` composed with the coercion
`GL n A →* Matrix n n A`. -/
theorem ofGL_eq_ofMatrix (ρ : Γ →* GL n A) :
    ofGL ρ = ofMatrix ((Units.coeHom (Matrix n n A)).comp ρ) :=
  (rfl)

/-- Passing a representation on a finite function space to invertible matrices and back recovers
its original action. The inverse of the matrix-to-linear units equivalence is written in simp
normal form. -/
@[simp]
theorem ofGL_mapEquiv_toMatrix_asGroupHom {G : Type*} [Group G]
    (ρ : Representation A G (n → A)) :
    ofGL ((Units.mapEquiv (LinearMap.toMatrixAlgEquiv' (R := A) (n := n)).toMulEquiv : _ →* _).comp
      ρ.asGroupHom) = ρ := by
  apply MonoidHom.ext
  intro g
  exact congrArg Units.val
    ((Units.mapEquiv (Matrix.toLinAlgEquiv' (R := A) (n := n)).toMulEquiv).apply_symm_apply
      (ρ.asGroupHom g))

/-- Viewing a homomorphism `r : Γ →* GL_n(R)` as a linear representation via
`Matrix.GeneralLinearGroup.toLin` agrees with `Representation.ofGL r`. -/
theorem coeHom_comp_toLin_eq_ofGL {R : Type*} [CommRing R] (r : Γ →* GL n R) :
    ((Units.coeHom _).comp (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp r) :
      Representation R Γ (n → R)) = ofGL r := by
  ext g v i
  simp [Matrix.toLin'_apply']

end Representation
