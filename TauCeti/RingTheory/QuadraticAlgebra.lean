/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Polynomial presentation of quadratic algebras

`QuadraticAlgebra.equivAdjoinRoot` identifies the two-coordinate model of a quadratic
algebra with the quotient by its monic quadratic relation, using the two universal properties.
-/

public section

open Polynomial

namespace QuadraticAlgebra

variable {R : Type*} [CommRing R]

/-- The quadratic algebra with relation `ω² + bω + d = 0` is the quotient by that relation. -/
noncomputable def equivAdjoinRoot (d b : R) :
    QuadraticAlgebra R (-d) (-b) ≃ₐ[R] AdjoinRoot (X ^ 2 + C b * X + C d) :=
  let p : R[X] := X ^ 2 + C b * X + C d
  let t : AdjoinRoot p := AdjoinRoot.root p
  let u : {x : AdjoinRoot p // x * x = (-d) • 1 + (-b) • x} := ⟨t, by
    have h := AdjoinRoot.eval₂_root p
    simp only [p, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C] at h
    rw [Algebra.smul_def, Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_neg, map_neg]
    linear_combination h⟩
  let f : QuadraticAlgebra R (-d) (-b) →ₐ[R] AdjoinRoot p := lift u
  let g : AdjoinRoot p →ₐ[R] QuadraticAlgebra R (-d) (-b) :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId R _) omega (by
      suffices h : p.eval₂ (algebraMap R (QuadraticAlgebra R (-d) (-b))) omega = 0 from h
      simp only [p, eval₂_add, eval₂_mul, eval₂_X, eval₂_C, sq,
        omega_mul_omega_eq_algebraMap, map_neg]
      ring)
  have hf : f omega = t := congrArg Subtype.val (lift.symm_apply_apply u)
  have hg : g t = omega := AdjoinRoot.liftAlgHom_root _ _ _ _
  AlgEquiv.ofAlgHom f g (AdjoinRoot.algHom_ext ((congrArg f hg).trans hf))
    (QuadraticAlgebra.algHom_ext ((congrArg g hf).trans hg))

/-- The coordinates of `z` give its coefficients on `1` and the class of `X`. -/
@[simp] theorem equivAdjoinRoot_apply (d b : R) (z : QuadraticAlgebra R (-d) (-b)) :
    equivAdjoinRoot d b z = z.re • 1 + z.im • AdjoinRoot.root (X ^ 2 + C b * X + C d) := by
  rw [equivAdjoinRoot, AlgEquiv.ofAlgHom_apply, lift_apply_apply]

/-- The inverse presentation sends the class of `X` to `ω`. -/
@[simp] theorem equivAdjoinRoot_symm_root (d b : R) :
    (equivAdjoinRoot d b).symm (AdjoinRoot.root (X ^ 2 + C b * X + C d)) = omega := by
  apply (equivAdjoinRoot d b).injective
  simp only [AlgEquiv.apply_symm_apply, equivAdjoinRoot_apply, re_omega, im_omega,
    zero_smul, one_smul, zero_add]

end QuadraticAlgebra
