/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.PolynomialAlgebra
import TauCeti.RingTheory.Kaehler.Diagonal

/-!
# The diagonal ideal of a polynomial algebra

The Taylor isomorphism `R[X] ⊗[R] R[X] ≃ₐ[R[X]] R[X][X]` translates the diagonal to the
origin in the outer indeterminate. Consequently the quotient by the `(m + 1)`-st power of the
diagonal ideal is the truncated polynomial ring.

Adapted from Tau Ceti PR #43231 by mo271, revision e185939.
-/

public section

noncomputable section

open Polynomial
open scoped TensorProduct

namespace TauCeti

variable (R : Type*) [CommRing R]

/-- The `R[X]`-algebra isomorphism `R[X] ⊗[R] R[X] ≃ₐ[R[X]] R[X][X]` obtained by composing
`(polyEquivTensor' R R[X]).symm` with `taylorEquiv X`: on pure tensors `p ⊗ₜ f` it produces
`p • taylor X (f.map C)` (i.e. `C p * f(X + T)` in the outer indeterminate `T`), sending the
diagonal generator `1 ⊗ₜ X - X ⊗ₜ 1` to the outer indeterminate `X`. -/
def polynomialTensorTaylorEquiv : R[X] ⊗[R] R[X] ≃ₐ[R[X]] R[X][X] :=
  (polyEquivTensor' R R[X]).symm.trans (taylorEquiv (X : R[X]))

@[simp]
theorem polynomialTensorTaylorEquiv_tmul (p f : R[X]) :
    polynomialTensorTaylorEquiv R (p ⊗ₜ[R] f) = p • taylor (X : R[X]) (f.map C) := by
  rw [polynomialTensorTaylorEquiv, AlgEquiv.trans_apply]
  have h : (polyEquivTensor' R R[X]).symm (p ⊗ₜ[R] f) = p • f.map C := by
    simp [Polynomial.algebraMap_eq]
  rw [h, map_smul]
  rw [← AlgEquiv.coe_toAlgHom, toAlgHom_taylorEquiv, taylorAlgHom_apply]

@[simp]
theorem polynomialTensorTaylorEquiv_one_tmul_X_sub_X_tmul_one :
    polynomialTensorTaylorEquiv R ((1 : R[X]) ⊗ₜ[R] X - X ⊗ₜ[R] (1 : R[X])) = X := by
  rw [map_sub, polynomialTensorTaylorEquiv_tmul, polynomialTensorTaylorEquiv_tmul]
  simp [Algebra.smul_def]

@[simp]
theorem polynomialTensorTaylorEquiv_symm_X :
    (polynomialTensorTaylorEquiv R).symm X =
      (1 : R[X]) ⊗ₜ[R] X - X ⊗ₜ[R] (1 : R[X]) := by
  apply (polynomialTensorTaylorEquiv R).injective
  simp

@[simp]
theorem polynomialTensorTaylorEquiv_symm_C (p : R[X]) :
    (polynomialTensorTaylorEquiv R).symm (C p) = p ⊗ₜ[R] (1 : R[X]) := by
  apply (polynomialTensorTaylorEquiv R).injective
  simp [Algebra.smul_def]

/-- Evaluating the constant term (`T = 0`) of `polynomialTensorTaylorEquiv R z` recovers the
diagonal multiplication `Algebra.TensorProduct.lmul' R z`. -/
theorem coeff_zero_polynomialTensorTaylorEquiv (z : R[X] ⊗[R] R[X]) :
    (polynomialTensorTaylorEquiv R z).coeff 0 = Algebra.TensorProduct.lmul' R z := by
  induction z using TensorProduct.inductionOn with
  | tmul p f =>
    simp [polynomialTensorTaylorEquiv_tmul, smul_eq_mul, eval_map, eval₂_C_X]
  | add x y hx hy =>
    rw [map_add, coeff_add, map_add, hx, hy]

/-- `polynomialTensorTaylorEquiv` carries the Kähler diagonal ideal of `R[X] / R` onto the principal
ideal `(X)` of `R[X][X]`. -/
theorem map_kaehlerDifferential_ideal_polynomialTensorTaylorEquiv :
    (KaehlerDifferential.ideal R R[X]).map (polynomialTensorTaylorEquiv R :
      R[X] ⊗[R] R[X] →+* R[X][X]) = Ideal.span {(X : R[X][X])} := by
  have h : polynomialTensorTaylorEquiv R (X ⊗ₜ[R] (1 : R[X]) - (1 : R[X]) ⊗ₜ[R] X) = -X := by
    simp [Algebra.smul_def]
  simp [KaehlerDifferential.ideal_eq_span_of_adjoin_eq_top adjoin_X, Ideal.map_span, h,
    Ideal.span_singleton_neg, -map_sub]

theorem map_kaehlerDifferential_ideal_pow_polynomialTensorTaylorEquiv (m : ℕ) :
    ((KaehlerDifferential.ideal R R[X]) ^ (m + 1)).map (polynomialTensorTaylorEquiv R :
      R[X] ⊗[R] R[X] →+* R[X][X]) = Ideal.span {(X : R[X][X]) ^ (m + 1)} := by
  rw [Ideal.map_pow, map_kaehlerDifferential_ideal_polynomialTensorTaylorEquiv,
    Ideal.span_singleton_pow]

/-- The `R[X]`-algebra isomorphism identifying the `m`-th infinitesimal neighborhood of the diagonal
`(R[X] ⊗[R] R[X]) ⧸ (KaehlerDifferential.ideal R R[X]) ^ (m + 1)` with the truncated
polynomial ring `R[X][X] ⧸ Ideal.span {X ^ (m + 1)}`. -/
def polynomialPrincipalPartsAlgEquiv (m : ℕ) :
    ((R[X] ⊗[R] R[X]) ⧸ (KaehlerDifferential.ideal R R[X]) ^ (m + 1)) ≃ₐ[R[X]]
      (R[X][X] ⧸ Ideal.span {(X : R[X][X]) ^ (m + 1)}) :=
  Ideal.quotientEquivAlg ((KaehlerDifferential.ideal R R[X]) ^ (m + 1))
    (Ideal.span {(X : R[X][X]) ^ (m + 1)}) (polynomialTensorTaylorEquiv R)
    (map_kaehlerDifferential_ideal_pow_polynomialTensorTaylorEquiv R m).symm

@[simp]
theorem polynomialPrincipalPartsAlgEquiv_mk (m : ℕ) (z : R[X] ⊗[R] R[X]) :
    polynomialPrincipalPartsAlgEquiv R m (Ideal.Quotient.mk _ z) =
      Ideal.Quotient.mk _ (polynomialTensorTaylorEquiv R z) :=
  Ideal.quotientEquivAlg_mk _ _ _ z

@[simp]
theorem polynomialPrincipalPartsAlgEquiv_symm_mk (m : ℕ) (p : R[X][X]) :
    (polynomialPrincipalPartsAlgEquiv R m).symm (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ ((polynomialTensorTaylorEquiv R).symm p) := by
  apply (polynomialPrincipalPartsAlgEquiv R m).injective
  simp

end TauCeti
