/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
import TauCeti.RingTheory.TensorProduct.MvPolynomial

/-!
# Standard étale algebras over a polynomial ring, after extension of the coefficients

Let `E = (A[X_σ][Y]/f)[1/g]` be a standard étale algebra over a polynomial ring `A[X_σ]`. Extension
of the coefficients along `A → k` gives the standard étale algebra over `k[X_σ]` with the same
equations. Mathlib's `StandardEtalePresentation.baseChange` treats the tensor product over
`A[X_σ]`; here the base change of `E` is taken over the ring of coefficients `A`.

## Main results

* `StandardEtalePresentation.exists_presentation_of_isPushout`: the statement for any algebra over
  `k[X_σ]` that is the base change of `E` along `A → k`.
* `StandardEtalePresentation.exists_presentation_tensorProduct`: the case of `k ⊗[A] E`.
-/

public section

open TensorProduct Polynomial

namespace StandardEtalePresentation

/-- **Extension of the coefficients of a standard étale algebra over a polynomial ring.** Let `E` be
the standard étale algebra `(A[X_σ][Y]/f)[1/g]`, let `T` be the base change of `E` along `A → k`,
and suppose that `T` is an algebra over `k[X_σ]` in which `X i` acts as the image of `X i` in `E`.
Then `T` has a standard étale presentation over `k[X_σ]` with the images of `f` and `g`, whose
generator is the image of the generator of `E`. -/
theorem exists_presentation_of_isPushout {A k σ E T : Type*} [CommRing A] [CommRing k] [CommRing E]
    [CommRing T] [Algebra A k] [Algebra A E] [Algebra A T] [Algebra k T] [Algebra E T]
    [IsScalarTower A k T] [IsScalarTower A E T] [Algebra.IsPushout A k E T]
    [Algebra (MvPolynomial σ A) E] [IsScalarTower A (MvPolynomial σ A) E]
    [Algebra (MvPolynomial σ k) T] [IsScalarTower k (MvPolynomial σ k) T]
    (P : StandardEtalePresentation (MvPolynomial σ A) E)
    (hX : ∀ i, algebraMap (MvPolynomial σ k) T (.X i) =
      algebraMap E T (algebraMap (MvPolynomial σ A) E (.X i))) :
    ∃ Q : StandardEtalePresentation (MvPolynomial σ k) T,
      Q.f = P.f.map (MvPolynomial.map (algebraMap A k)) ∧
      Q.g = P.g.map (MvPolynomial.map (algebraMap A k)) ∧ Q.x = algebraMap E T P.x := by
  let : Algebra (MvPolynomial σ A) (MvPolynomial σ k) := MvPolynomial.algebraMvPolynomial
  let : Algebra (MvPolynomial σ A) T := Algebra.compHom _ (algebraMap (MvPolynomial σ A) E)
  have : IsScalarTower (MvPolynomial σ A) E T := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (MvPolynomial σ A) (MvPolynomial σ k) T :=
    have : IsScalarTower A (MvPolynomial σ A) T := .of_algebraMap_eq fun a ↦ by
      rw [IsScalarTower.algebraMap_apply (MvPolynomial σ A) E T,
        ← IsScalarTower.algebraMap_apply A (MvPolynomial σ A) E,
        ← IsScalarTower.algebraMap_apply A E T]
    MvPolynomial.isScalarTower_of_algebraMap_X fun i ↦
      (hX i).trans (IsScalarTower.algebraMap_apply (MvPolynomial σ A) E T _).symm
  have := MvPolynomial.isPushout_of_isPushout A k (σ := σ) (E := E) (T := T)
  let e := Algebra.IsPushout.equiv (MvPolynomial σ A) (MvPolynomial σ k) E T
  -- By definition, `baseChange` maps the coefficients of `f` and `g` and has generator `1 ⊗ x`,
  -- `mapEquiv` keeps `f` and `g` and applies `e` to the generator, and the algebra map
  -- `A[X_σ] → k[X_σ]` is `MvPolynomial.map`.
  refine ⟨P.baseChange.mapEquiv e, rfl, rfl, ?_⟩
  exact (Algebra.IsPushout.equiv_tmul _ _ _ _ 1 P.x).trans (by rw [map_one, one_mul])

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- **Standard étale algebras over a polynomial ring, after extension of the coefficients.** If `E`
is the standard étale algebra `(A[X_σ][Y]/f)[1/g]`, then `k ⊗[A] E` is the standard étale algebra
`(k[X_σ][Y]/f)[1/g]`: the `k`-algebra structure of `k ⊗[A] E` extends to a `k[X_σ]`-algebra
structure in which `X i` acts as `1 ⊗ X i`, and for this structure `k ⊗[A] E` has a standard étale
presentation with the images of `f` and `g` and with generator `1 ⊗ x`. -/
theorem exists_presentation_tensorProduct {A σ E : Type*} [CommRing A] [CommRing E]
    [Algebra A E] [Algebra (MvPolynomial σ A) E] [IsScalarTower A (MvPolynomial σ A) E]
    (P : StandardEtalePresentation (MvPolynomial σ A) E) (k : Type*) [CommRing k] [Algebra A k] :
    ∃ (_ : Algebra (MvPolynomial σ k) (k ⊗[A] E))
      (_ : IsScalarTower k (MvPolynomial σ k) (k ⊗[A] E))
      (Q : StandardEtalePresentation (MvPolynomial σ k) (k ⊗[A] E)),
      (∀ i, algebraMap (MvPolynomial σ k) (k ⊗[A] E) (.X i) =
        1 ⊗ₜ algebraMap (MvPolynomial σ A) E (.X i)) ∧
      Q.f = P.f.map (MvPolynomial.map (algebraMap A k)) ∧
      Q.g = P.g.map (MvPolynomial.map (algebraMap A k)) ∧ Q.x = 1 ⊗ₜ P.x := by
  let ψ : MvPolynomial σ k →ₐ[k] k ⊗[A] E :=
    MvPolynomial.aeval fun i ↦ 1 ⊗ₜ[A] algebraMap (MvPolynomial σ A) E (.X i)
  let : Algebra (MvPolynomial σ k) (k ⊗[A] E) := ψ.toAlgebra
  have : IsScalarTower k (MvPolynomial σ k) (k ⊗[A] E) :=
    .of_algebraMap_eq fun x ↦ (ψ.commutes x).symm
  -- The `k[X_σ]`-algebra structure is the one of `ψ`, so its structure map is `ψ`.
  have hX (i : σ) : algebraMap (MvPolynomial σ k) (k ⊗[A] E) (.X i) =
      1 ⊗ₜ algebraMap (MvPolynomial σ A) E (.X i) := MvPolynomial.aeval_X _ i
  obtain ⟨Q, hf, hg, hx⟩ := P.exists_presentation_of_isPushout (T := k ⊗[A] E) hX
  exact ⟨inferInstance, inferInstance, Q, hX, hf, hg, hx⟩

end StandardEtalePresentation
