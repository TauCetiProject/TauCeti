/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Polynomial quotients and coefficient extension

Monomials span every polynomial quotient, and a constant factor `C a` acts on a class through
scalar multiplication by `a`. The canonical tensor-product equivalence identifies
coefficient extension of a quotient with the quotient by the extended ideal.
`MvPolynomial.isBaseChange_quotientMap_mapAlgHom` expresses this as a base-change property.
For a coefficient ideal `J`, `MvPolynomial.quotQuotEquivQuotMap` identifies reduction
of the polynomial quotient modulo `J` with the quotient by the reduced relations.
We also give simplification lemmas for both directions of the equivalence between polynomials over a
quotient ring and the polynomial ring modulo the extended coefficient ideal, and the variant
`MvPolynomial.quotientMapCEquiv` for a ring that is only isomorphic to the quotient.
-/

public section

open TensorProduct

namespace MvPolynomial

variable {n A B : Type*} [CommRing A] [CommRing B]

/-- The images of the monomials span `A[n] ⧸ I` as an `A`-module. -/
@[simp]
theorem _root_.Ideal.span_range_mk_monomial_eq_top (I : Ideal (MvPolynomial n A)) :
    Submodule.span A (Set.range fun m : n →₀ ℕ ↦ Ideal.Quotient.mk I (monomial m 1)) = ⊤ := by
  have := congrArg (Submodule.map (Ideal.Quotient.mkₐ A I).toLinearMap)
    (basisMonomials n A).span_eq
  rwa [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.mpr
    (Ideal.Quotient.mkₐ_surjective A I), ← Set.range_comp, coe_basisMonomials] at this

/-- In a polynomial quotient, the class of `C a * p` is `a` times the class of `p`. -/
theorem _root_.Ideal.Quotient.mk_C_mul (I : Ideal (MvPolynomial n A)) (a : A)
    (p : MvPolynomial n A) : Ideal.Quotient.mk I (C a * p) = a • Ideal.Quotient.mk I p := by
  rw [C_mul', ← Ideal.Quotient.mkₐ_eq_mk A, map_smul]

variable [Algebra A B]

/-- Coefficient extension commutes with forming a polynomial quotient. -/
noncomputable def _root_.Ideal.tensorQuotientMvPolynomialEquiv (I : Ideal (MvPolynomial n A)) :
    B ⊗[A] (MvPolynomial n A ⧸ I) ≃ₐ[B]
      MvPolynomial n B ⧸ I.map (map (algebraMap A B)) :=
  (Algebra.TensorProduct.tensorQuotientEquiv B (MvPolynomial n A) B I).trans
    (Ideal.quotientEquivAlg _ _ (algebraTensorAlgEquiv A B) (by
      rw [Ideal.map_map]
      congr 1
      exact RingHom.ext fun p ↦ by simp))

/-- The coefficient-extension comparison sends a pure tensor to its scalar polynomial class. -/
@[simp]
theorem _root_.Ideal.tensorQuotientMvPolynomialEquiv_tmul
    (I : Ideal (MvPolynomial n A)) (b : B) (p : MvPolynomial n A) :
    I.tensorQuotientMvPolynomialEquiv (b ⊗ₜ[A] Ideal.Quotient.mk I p) =
      b • Ideal.Quotient.mk (I.map (map (algebraMap A B))) (map (algebraMap A B) p) := by
  rw [Ideal.tensorQuotientMvPolynomialEquiv, AlgEquiv.trans_apply,
    Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul, Ideal.quotientEquivAlg_mk,
    algebraTensorAlgEquiv_tmul, ← Ideal.Quotient.mkₐ_eq_mk B, map_smul]

/-- The quotient of a multivariate polynomial ring by an extended ideal realizes base change
of the original quotient along the coefficient homomorphism. -/
theorem isBaseChange_quotientMap_mapAlgHom {R S σ : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (I : Ideal (MvPolynomial σ R)) (J : Ideal (MvPolynomial σ S))
    (hJ : J = I.map (map (algebraMap R S))) :
    IsBaseChange S (Ideal.quotientMapₐ (I := I) J (mapAlgHom (Algebra.ofId R S))
      (by rw [hJ]; exact Ideal.le_comap_map)).toLinearMap := by
  subst J
  refine IsBaseChange.of_equiv (I.tensorQuotientMvPolynomialEquiv (B := S)).toLinearEquiv
    fun x ↦ ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [AlgEquiv.toLinearEquiv_apply, Ideal.tensorQuotientMvPolynomialEquiv_tmul, one_smul,
    AlgHom.toLinearMap_apply, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk,
    mapAlgHom_apply, Algebra.toRingHom_ofId]

end MvPolynomial

namespace MvPolynomial

variable {σ R : Type*} [CommRing R] {I : Ideal R}

/-- `quotientEquivQuotientMvPolynomial I` sends `p.map (mk I)` to `mk (I.map C) p`. -/
@[simp] theorem quotientEquivQuotientMvPolynomial_map_mk (p : MvPolynomial σ R) :
    quotientEquivQuotientMvPolynomial I (p.map (Ideal.Quotient.mk I)) =
      Ideal.Quotient.mk (Ideal.map C I : Ideal (MvPolynomial σ R)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [quotientEquivQuotientMvPolynomial]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    simp [quotientEquivQuotientMvPolynomial]

/-- `(quotientEquivQuotientMvPolynomial I).symm` sends `mk (I.map C) p` to `p.map (mk I)`. -/
@[simp] theorem quotientEquivQuotientMvPolynomial_symm_mk (p : MvPolynomial σ R) :
    (quotientEquivQuotientMvPolynomial I).symm
        (Ideal.Quotient.mk (Ideal.map C I : Ideal (MvPolynomial σ R)) p) =
      p.map (Ideal.Quotient.mk I) := by
  rw [AlgEquiv.symm_apply_eq, quotientEquivQuotientMvPolynomial_map_mk]

/-- Reducing a polynomial quotient modulo a coefficient ideal is equivalent to taking
the quotient of the reduced polynomial ring by the reduced relations. -/
noncomputable def quotQuotEquivQuotMap (I : Ideal (MvPolynomial σ R)) (J : Ideal R) :
    ((MvPolynomial σ R ⧸ I) ⧸ J.map (algebraMap R (MvPolynomial σ R ⧸ I))) ≃ₐ[R ⧸ J]
      MvPolynomial σ (R ⧸ J) ⧸ I.map (map (Ideal.Quotient.mk J)) :=
  (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (MvPolynomial σ R ⧸ I) J).trans
    (I.tensorQuotientMvPolynomialEquiv (B := R ⧸ J))

/-- The equivalence sends the double class of a polynomial to the class of its reduction
modulo the coefficient ideal. -/
@[simp]
theorem quotQuotEquivQuotMap_mk_mk (I : Ideal (MvPolynomial σ R)) (J : Ideal R)
    (x : MvPolynomial σ R) :
    quotQuotEquivQuotMap I J (Ideal.Quotient.mk _ (Ideal.Quotient.mk I x)) =
      Ideal.Quotient.mk _ (map (Ideal.Quotient.mk J) x) := by
  rw [quotQuotEquivQuotMap, AlgEquiv.trans_apply,
    Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk]
  simpa only [one_smul, Ideal.Quotient.algebraMap_eq] using
    I.tensorQuotientMvPolynomialEquiv_tmul (1 : R ⧸ J) x

/-- The inverse sends a reduced polynomial class to the double class of the original
polynomial. -/
@[simp]
theorem quotQuotEquivQuotMap_symm_mk_map (I : Ideal (MvPolynomial σ R)) (J : Ideal R)
    (x : MvPolynomial σ R) :
    (quotQuotEquivQuotMap I J).symm (Ideal.Quotient.mk _ (map (Ideal.Quotient.mk J) x)) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk I x) := by
  rw [AlgEquiv.symm_apply_eq, quotQuotEquivQuotMap_mk_mk]

variable {S B : Type*} [CommRing S] [CommRing B] [Algebra S R] [Algebra S B]

variable (σ) in
/-- An isomorphism `R ⧸ I ≃ B` identifies the quotient of a polynomial ring over `R` by the
extension of `I` with the polynomial ring over `B`. -/
noncomputable def quotientMapCEquiv (I : Ideal R) (e : (R ⧸ I) ≃ₐ[S] B) :
    (MvPolynomial σ R ⧸ I.map C) ≃ₐ[S] MvPolynomial σ B :=
  ((quotientEquivQuotientMvPolynomial I).symm.restrictScalars S).trans (mapAlgEquiv σ e)

/-- `quotientMapCEquiv σ I e` applies `e` to the classes of the coefficients. -/
@[simp]
theorem quotientMapCEquiv_mk (I : Ideal R) (e : (R ⧸ I) ≃ₐ[S] B) (p : MvPolynomial σ R) :
    quotientMapCEquiv σ I e (Ideal.Quotient.mk _ p) =
      map ((e : R ⧸ I →+* B).comp (Ideal.Quotient.mk I)) p := by
  simp [quotientMapCEquiv, map_map]

/-- The inverse of `quotientMapCEquiv σ I e` sends a variable to its class. -/
@[simp]
theorem quotientMapCEquiv_symm_X (I : Ideal R) (e : (R ⧸ I) ≃ₐ[S] B) (i : σ) :
    (quotientMapCEquiv σ I e).symm (X i) = Ideal.Quotient.mk _ (X i) := by
  rw [AlgEquiv.symm_apply_eq, quotientMapCEquiv_mk, map_X]

/-- The inverse of `quotientMapCEquiv σ I e` sends the constant given by the class of `r` to the
class of the constant `r`. -/
@[simp]
theorem quotientMapCEquiv_symm_C (I : Ideal R) (e : (R ⧸ I) ≃ₐ[S] B) (r : R) :
    (quotientMapCEquiv σ I e).symm (C (e (Ideal.Quotient.mk I r))) =
      Ideal.Quotient.mk _ (C r) := by
  simp [AlgEquiv.symm_apply_eq]

end MvPolynomial
