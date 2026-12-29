/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Renaming variables as a graded ring homomorphism

Renaming the variables of a polynomial along a map `f : σ → τ` preserves homogeneity and degree
(Mathlib's `MvPolynomial.IsHomogeneous.rename_isHomogeneous`). So `MvPolynomial.rename f` is a
graded ring homomorphism for the gradings by total degree, `MvPolynomial.renameGraded f`. It is
functorial in `f`.
-/

public section

namespace MvPolynomial

variable {σ τ υ R : Type*} [CommSemiring R]

variable (R) in
/-- Renaming the variables along `f : σ → τ`, as a graded ring homomorphism for the gradings of the
polynomial rings by total degree. -/
@[expose] noncomputable def renameGraded (f : σ → τ) :
    homogeneousSubmodule σ R →+*ᵍ homogeneousSubmodule τ R where
  __ := (rename f : MvPolynomial σ R →ₐ[R] MvPolynomial τ R).toRingHom
  map_mem hp := (mem_homogeneousSubmodule _ _).mpr
    (((mem_homogeneousSubmodule _ _).mp hp).rename_isHomogeneous)

/-- The graded renaming has the same values as `MvPolynomial.rename`. -/
@[simp]
theorem renameGraded_apply (f : σ → τ) (p : MvPolynomial σ R) :
    renameGraded R f p = rename f p := (rfl)

variable (σ R) in
/-- Renaming the variables along the identity is the identity. -/
@[simp]
theorem renameGraded_id : renameGraded R (id : σ → σ) = .id (homogeneousSubmodule σ R) :=
  GradedRingHom.ext fun p ↦ by simp

/-- Renaming along `f` and then along `g` is renaming along `g ∘ f`. -/
@[simp]
theorem renameGraded_comp_renameGraded (f : σ → τ) (g : τ → υ) :
    (renameGraded R g).comp (renameGraded R f) = renameGraded R (g ∘ f) :=
  GradedRingHom.ext fun p ↦ by simp [rename_rename]

end MvPolynomial
