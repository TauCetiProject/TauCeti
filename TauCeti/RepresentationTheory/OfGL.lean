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

* `Representation.ofGL ρ`: the linear representation on `n → A` of a homomorphism
  `ρ : Γ →* GL_n(A)`.
* `Representation.ofGL_mapEquiv_toMatrix_asGroupHom`: converting an action on `n → A` to
  invertible matrices and back recovers the action.
* `Representation.coeHom_comp_toLin_eq_ofGL`: viewing `r : Γ →* GL_n(R)` as a representation via
  `Matrix.GeneralLinearGroup.toLin` agrees with `Representation.ofGL r`.
* `Representation.coeHom_comp_toLin_comp_toLin_symm_asGroupHom`: passing a representation on `n → R`
  through `Matrix.GeneralLinearGroup.toLin.symm` and back via `Matrix.GeneralLinearGroup.toLin`
  recovers it.
* `Representation.ofGL_toLin_symm_comp_asGroupHom`: taking `Representation.ofGL` after
  `Matrix.GeneralLinearGroup.toLin.symm` recovers the original representation.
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

/-- Viewing a homomorphism `r : Γ →* GL_n(R)` as a linear representation via
`Matrix.GeneralLinearGroup.toLin` agrees with `Representation.ofGL r`. -/
theorem coeHom_comp_toLin_eq_ofGL {R : Type*} [CommRing R] (r : Γ →* GL n R) :
    ((Units.coeHom _).comp (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp r) :
      Representation R Γ (n → R)) = ofGL r := by
  ext g v i
  simp [Matrix.toLin'_apply']

/-- Converting a representation on `n → R` to `GL_n(R)` via `Matrix.GeneralLinearGroup.toLin.symm`
and back via `Matrix.GeneralLinearGroup.toLin` recovers the original representation. -/
theorem coeHom_comp_toLin_comp_toLin_symm_asGroupHom {G R : Type*} [Group G] [CommRing R]
    (ρ : Representation R G (n → R)) :
    ((Units.coeHom _).comp (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp
      (Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom.comp ρ.asGroupHom)) :
      Representation R G (n → R)) = ρ :=
  MonoidHom.ext fun g ↦ congrArg Units.val
    (Matrix.GeneralLinearGroup.toLin.apply_symm_apply (ρ.asGroupHom g))

/-- Passing a representation on `n → R` to `GL_n(R)` via `Matrix.GeneralLinearGroup.toLin.symm`
and taking `Representation.ofGL` recovers the original representation. -/
theorem ofGL_toLin_symm_comp_asGroupHom {G R : Type*} [Group G] [CommRing R]
    (ρ : Representation R G (n → R)) :
    ofGL (Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom.comp ρ.asGroupHom) = ρ :=
  (coeHom_comp_toLin_eq_ofGL _).symm.trans (coeHom_comp_toLin_comp_toLin_symm_asGroupHom ρ)

end Representation
