/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# The representation of a homomorphism into `GL_n(A)`

A homomorphism `ρ : Γ →* GL_n(A)`, where `GL_n(A) = Matrix.GeneralLinearGroup n A`, defines the
linear representation `Representation.ofGL ρ` of `Γ` on `n → A`, in which `g` acts by the matrix
`ρ g`.

## Main definitions

* `Representation.ofGL ρ`: the linear representation on `n → A` of a homomorphism
  `ρ : Γ →* GL_n(A)`.
* `Representation.ofGL_mapEquiv_toMatrix_asGroupHom`: converting an action on `n → A` to
  invertible matrices and back recovers the action.
* `Representation.toLinearEquivHom ρ`: conversely, a representation of a group as a homomorphism
  into the linear automorphisms of its carrier.
-/

public section

noncomputable section

open Matrix

namespace Representation

variable {Γ A : Type*} [Monoid Γ] [CommSemiring A] {n : Type*} [Fintype n] [DecidableEq n]

/-- The linear representation on `n → A` of a homomorphism `Γ →* GL_n(A)`, by matrix
multiplication. -/
def ofGL (ρ : Γ →* GL n A) : Representation A Γ (n → A) :=
  (Matrix.toLinAlgEquiv'.toMonoidHom.comp (Units.coeHom (Matrix n n A))).comp ρ

@[simp]
theorem ofGL_apply (ρ : Γ →* GL n A) (g : Γ) : ofGL ρ g = Matrix.toLin' (ρ g : Matrix n n A) :=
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

section ToLinearEquivHom

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]

/-- A representation of a group `G` on `V`, as a homomorphism from `G` to the linear
automorphisms of `V`. -/
def toLinearEquivHom (ρ : Representation k G V) : G →* (V ≃ₗ[k] V) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv k V).toMonoidHom.comp ρ.asGroupHom

@[simp]
theorem toLinearEquivHom_apply (ρ : Representation k G V) (g : G) (x : V) :
    ρ.toLinearEquivHom g x = ρ g x :=
  (rfl)

@[simp]
theorem toLinearEquivHom_symm_apply (ρ : Representation k G V) (g : G) (x : V) :
    (ρ.toLinearEquivHom g).symm x = ρ g⁻¹ x :=
  (rfl)

@[simp]
theorem toLinearEquivHom_toLinearMap (ρ : Representation k G V) (g : G) :
    (ρ.toLinearEquivHom g : V →ₗ[k] V) = ρ g :=
  (rfl)

end ToLinearEquivHom

end Representation
