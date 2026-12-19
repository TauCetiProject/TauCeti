/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Ideal
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# Polynomial automorphisms: the Jacobian and coordinates

An `R`-algebra endomorphism `φ` of `R[X_σ]` is determined by the family `(φ (X i))ᵢ` of its values
on the variables, and composition of endomorphisms is substitution of these families
(Mathlib's `MvPolynomial.aeval_unique` and `MvPolynomial.comp_aeval`). This file studies the
Jacobian of such families, and the *coordinates*, the values `α (X i)` of an automorphism `α`.

By the chain rule (`TauCeti.jacobian_aeval`), the Jacobian determinant of `φ.comp ψ` is that of
`ψ`, with `φ` applied, times that of `φ`. For an automorphism `α`, composing with `α.symm` gives
the Jacobian determinant of the identity, which is one, so the Jacobian determinant of `α` is a
unit of `R[X_σ]`; over a reduced ring it is a nonzero constant. Evaluating at a point, the
Jacobian matrix of `α` is invertible everywhere, in particular at the origin, where it records
the linear coefficients of the `α (X i)`. So the linear part of every coordinate is nonzero.

A coordinate `α (X i)` is the image of the variable `X i` under a ring automorphism. Hence it is
prime over a domain, and the quotient of `R[X_σ]` by it is the polynomial ring in the remaining
variables; in two variables the quotient is a polynomial ring `R[X]` in one variable.

## Main results

* `AlgHom.jacobian_comp`: the chain rule for Jacobian determinants of endomorphisms.
* `AlgEquiv.isUnit_jacobian`: the Jacobian determinant of an automorphism is a unit.
* `AlgEquiv.exists_jacobian_eq_C`: over a reduced ring it is a constant unit.
* `AlgEquiv.isUnit_jacobiMatrixAt`: the Jacobian matrix of an automorphism is invertible at every
  point.
* `AlgEquiv.exists_coeff_single_apply_X_ne_zero`: every coordinate has a nonzero linear
  coefficient.
* `AlgEquiv.prime_apply_X`: over a domain, every coordinate is prime.
* `AlgEquiv.quotientSpanApplyXEquiv`: the quotient by a coordinate `α (X i)` is the polynomial
  ring in the variables other than `X i`; `AlgEquiv.quotientSpanApplyXEquivPolynomial` is the
  case of two variables, with quotient `R[X]`.

For the polynomial ring in one variable, see `AlgEquiv.exists_apply_X_eq_C_mul_X_add_C`: over a
reduced ring every automorphism of `R[X]` is `X ↦ a X + b` with `a` a unit.
-/

public section

open MvPolynomial TauCeti

variable {R σ : Type*} [CommRing R]

namespace AlgHom

/-- **The chain rule for endomorphisms.** The Jacobian determinant of the family
`((φ.comp ψ) (X i))ᵢ` is the Jacobian determinant of `ψ`, with `φ` applied, times that of `φ`. -/
theorem jacobian_comp [Fintype σ] [DecidableEq σ] (φ ψ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) :
    jacobian (fun i ↦ (φ.comp ψ) (X i)) =
      φ (jacobian fun i ↦ ψ (X i)) * jacobian fun i ↦ φ (X i) := by
  have hφ : ∀ p, φ p = aeval (fun i ↦ φ (X i)) p := fun p ↦ DFunLike.congr_fun (aeval_unique φ) p
  simp only [AlgHom.comp_apply]
  rw [show (fun i ↦ φ (ψ (X i))) = fun i ↦ aeval (fun i ↦ φ (X i)) (ψ (X i)) from
    funext fun i ↦ hφ _, hφ (jacobian _)]
  exact jacobian_aeval _ _

end AlgHom

namespace AlgEquiv

section Jacobian

variable [Fintype σ] [DecidableEq σ] (α : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R)

/-- The Jacobian determinant of an automorphism of `R[X_σ]` is a unit. -/
theorem isUnit_jacobian : IsUnit (jacobian fun i ↦ α (X i)) := by
  have h := AlgHom.jacobian_comp (α : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)
    (α.symm : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)
  simp only [AlgEquiv.comp_symm, AlgHom.id_apply, jacobian_X] at h
  exact IsUnit.of_mul_eq_one_right _ h.symm

/-- Over a reduced ring, the Jacobian determinant of an automorphism of `R[X_σ]` is a constant
unit. Reducedness is needed: over `R = ℚ[ε]/(ε²)`, the automorphism `X ↦ X + ε X²` of `R[X]`, with
inverse `X ↦ X - ε X²`, has Jacobian determinant `1 + 2 ε X`. -/
theorem exists_jacobian_eq_C [IsReduced R] :
    ∃ c : Rˣ, (jacobian fun i ↦ α (X i)) = C (c : R) := by
  obtain ⟨r, ⟨c, rfl⟩, h⟩ := isUnit_iff_eq_C_of_isReduced.1 α.isUnit_jacobian
  exact ⟨c, h⟩

/-- The Jacobian matrix of an automorphism of `R[X_σ]` is invertible at every point. -/
theorem isUnit_jacobiMatrixAt (v : σ → R) : IsUnit (jacobiMatrixAt (fun i ↦ α (X i)) v) := by
  rw [Matrix.isUnit_iff_isUnit_det, ← eval_jacobian]
  exact α.isUnit_jacobian.map (eval v)

omit [Fintype σ] [DecidableEq σ] in
/-- **The linear part of a coordinate is nonzero.** Every value `α (X i)` of an automorphism `α`
of `R[X_σ]`, in finitely many variables over a nontrivial ring, has a nonzero coefficient on some
variable `X j`. -/
theorem exists_coeff_single_apply_X_ne_zero [Finite σ] [Nontrivial R] (i : σ) :
    ∃ j, (α (X i)).coeff (Finsupp.single j 1) ≠ 0 := by
  classical
  have := Fintype.ofFinite σ
  by_contra! h
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 (α.isUnit_jacobiMatrixAt 0)
  rw [jacobiMatrixAt_zero, Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by simp [h]] at hdet
  exact not_isUnit_zero hdet

end Jacobian

section Coordinate

variable (α : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R)

/-- Over a domain, every coordinate `α (X i)` of an automorphism of `R[X_σ]` is prime, in
particular irreducible. -/
theorem prime_apply_X [IsDomain R] (i : σ) : Prime (α (X i)) :=
  (MulEquiv.prime_iff α).2 prime_X

/-- The automorphism `α.symm` carries the ideal spanned by the coordinate `α (X i)` onto the ideal
spanned by `X i`. -/
theorem map_span_apply_X (i : σ) :
    (Ideal.span {α (X i)}).map (α.symm : MvPolynomial σ R →+* MvPolynomial σ R) =
      Ideal.span {X i} := by
  simp [Ideal.map_span]

/-- **The quotient by a coordinate.** For an automorphism `α` of `R[X_σ]`, the quotient of
`R[X_σ]` by the coordinate `α (X i)` is the polynomial ring in the variables other than `X i`. -/
noncomputable def quotientSpanApplyXEquiv (i : σ) :
    (MvPolynomial σ R ⧸ Ideal.span {α (X i)}) ≃ₐ[R] MvPolynomial {j // j ≠ i} R :=
  (Ideal.quotientEquivAlg _ _ α.symm (α.map_span_apply_X i).symm).trans <|
    (Ideal.quotientEquivAlgOfEq R (by rw [Set.image_singleton])).trans <|
      (quotientSpanXImageEquiv R {i}).trans <|
        renameEquiv R (Equiv.subtypeEquivRight fun _ ↦ Set.mem_singleton_iff.not)

/-- The isomorphism `quotientSpanApplyXEquiv` sends the class of every other coordinate
`α (X j)`, `j ≠ i`, to the corresponding variable. -/
@[simp]
theorem quotientSpanApplyXEquiv_mk_apply_X {i j : σ} (hj : j ≠ i) :
    α.quotientSpanApplyXEquiv i (Ideal.Quotient.mk _ (α (X j))) = X ⟨j, hj⟩ := by
  simp only [quotientSpanApplyXEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlg_mk,
    AlgEquiv.symm_apply_apply, Ideal.quotientEquivAlgOfEq_mk]
  rw [quotientSpanXImageEquiv_mk_X_of_notMem (Set.mem_singleton_iff.not.2 hj), renameEquiv_apply,
    rename_X, Equiv.subtypeEquivRight_apply]

/-- **The quotient by a coordinate of the plane.** For an automorphism `α` of `R[x, y]`, the
quotient of `R[x, y]` by a coordinate `α (X i)` is a polynomial ring `R[X]` in one variable. -/
noncomputable def quotientSpanApplyXEquivPolynomial (α : MvPolynomial (Fin 2) R ≃ₐ[R]
    MvPolynomial (Fin 2) R) (i : Fin 2) :
    (MvPolynomial (Fin 2) R ⧸ Ideal.span {α (X i)}) ≃ₐ[R] Polynomial R :=
  letI : Unique {j : Fin 2 // j ≠ i} := (finSuccAboveEquiv i).symm.unique
  (α.quotientSpanApplyXEquiv i).trans (uniqueAlgEquiv R _)

/-- The isomorphism `quotientSpanApplyXEquivPolynomial` sends the class of the other coordinate
`α (X j)`, `j ≠ i`, to the variable `X`. -/
@[simp]
theorem quotientSpanApplyXEquivPolynomial_mk_apply_X
    (α : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R) {i j : Fin 2} (hj : j ≠ i) :
    α.quotientSpanApplyXEquivPolynomial i (Ideal.Quotient.mk _ (α (X j))) = Polynomial.X := by
  simp [quotientSpanApplyXEquivPolynomial, hj]

end Coordinate

end AlgEquiv
