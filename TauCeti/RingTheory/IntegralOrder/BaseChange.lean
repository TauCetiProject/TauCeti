/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.RingTheory.IntegralOrder.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.TensorProduct.Pi
import TauCeti.Algebra.Matrix.BaseChange
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.Algebra.TensorProduct.Subalgebra

/-!
# Scalar extension of an order and of its ambient algebra

Let `R` be a domain with fraction field `F`, and `Λ` an `R`-order in an `F`-algebra `B`. Then `B` is
the scalar extension `F ⊗[R] Λ` of `Λ` (`Subalgebra.isBaseChange_val`), and for every `F`-algebra
`K` the scalar extensions `K ⊗[R] Λ` and `K ⊗[F] B` agree
(`TauCeti.IntegralOrder.IsOrder.baseChangeAlgEquiv`).

Let `A` be an `R`-algebra and `K ⊇ F` its fraction field. An isomorphism of `A ⊗[R] Λ` with a
product of matrix algebras over the integral closures of `A` in algebraic extensions `L i` of `K`
extends to an isomorphism of `K ⊗[F] B` with the product of the matrix algebras over the `L i`
(`TauCeti.IntegralOrder.IsOrder.exists_algEquiv_pi_matrix_of_integralClosure`).
-/

public section

open scoped nonZeroDivisors TensorProduct

namespace TauCeti.IntegralOrder.IsOrder

section Equiv

variable {R F B : Type*} [CommRing R] [Field F] [Ring B] [Algebra R F] [IsFractionRing R F]
  [Algebra F B] [Algebra R B] [IsScalarTower R F B] {Λ : Subalgebra R B}

/-- For an algebra `K` over the fraction field, an order and its ambient algebra have the same
scalar extension to `K`. -/
noncomputable def baseChangeAlgEquiv (hΛ : IsOrder F Λ) (K : Type*) [CommRing K] [Algebra R K]
    [Algebra F K] [IsScalarTower R F K] : K ⊗[R] Λ ≃ₐ[K] K ⊗[F] B :=
  (Algebra.TensorProduct.baseChangeTowerAlgEquiv R F Λ K).symm.trans
    (Algebra.TensorProduct.congr .refl (Λ.isBaseChange_val R⁰ hΛ.span_eq_top).algEquiv)

@[simp]
theorem baseChangeAlgEquiv_tmul (hΛ : IsOrder F Λ) {K : Type*} [CommRing K] [Algebra R K]
    [Algebra F K] [IsScalarTower R F K] (a : K) (x : Λ) :
    hΛ.baseChangeAlgEquiv K (a ⊗ₜ x) = a ⊗ₜ (x : B) := by
  simp [baseChangeAlgEquiv]

@[simp]
theorem baseChangeAlgEquiv_symm_tmul (hΛ : IsOrder F Λ) {K : Type*} [CommRing K] [Algebra R K]
    [Algebra F K] [IsScalarTower R F K] (a : K) (x : Λ) :
    (hΛ.baseChangeAlgEquiv K).symm (a ⊗ₜ (x : B)) = a ⊗ₜ x := by
  rw [AlgEquiv.symm_apply_eq, baseChangeAlgEquiv_tmul]

end Equiv

section Matrix

variable {R F A K B : Type*} [CommRing R] [Field F] [Algebra R F] [IsFractionRing R F] [CommRing A]
  [Algebra R A] [Field K] [Algebra A K] [IsFractionRing A K] [Algebra F K]
  [Algebra R K] [IsScalarTower R A K] [IsScalarTower R F K] [Ring B] [Algebra F B] [Algebra R B]
  [IsScalarTower R F B] {Λ : Subalgebra R B}

/-- A presentation of `A ⊗[R] Λ` as a product of matrix algebras over the integral closures of `A`
in algebraic extensions `L i` of its fraction field `K` extends to a presentation of `K ⊗[F] B` as
the product of the matrix algebras over the `L i`. -/
theorem exists_algEquiv_pi_matrix_of_integralClosure (hΛ : IsOrder F Λ) {ι : Type*} [Finite ι]
    {n : ι → ℕ} {L : ι → Type*}
    [∀ i, Field (L i)] [∀ i, Algebra K (L i)] [∀ i, Algebra A (L i)]
    [∀ i, IsScalarTower A K (L i)] [∀ i, Algebra.IsAlgebraic K (L i)]
    (e : A ⊗[R] Λ ≃ₐ[A] ∀ i, Matrix (Fin (n i)) (Fin (n i)) (integralClosure A (L i))) :
    ∃ e' : K ⊗[F] B ≃ₐ[K] ∀ i, Matrix (Fin (n i)) (Fin (n i)) (L i),
      ∀ (x : Λ) (i : ι), e' (1 ⊗ₜ (x : B)) i =
        (e (1 ⊗ₜ x) i).map (algebraMap (integralClosure A (L i)) (L i)) := by
  classical
  have := Fintype.ofFinite ι
  have : IsDomain A := (IsFractionRing.isDomain_iff_isField (K := K)).2 (Field.toIsField K)
  have (i : ι) : Algebra.IsPushout A K (integralClosure A (L i)) (L i) := by
    have := IsIntegralClosure.isLocalization A K (L i) (integralClosure A (L i))
    exact (Algebra.isPushout_of_isLocalization A⁰ K (integralClosure A (L i)) (L i)).symm
  let E : K ⊗[A] (∀ i, Matrix (Fin (n i)) (Fin (n i)) (integralClosure A (L i))) ≃ₐ[K]
      ∀ i, Matrix (Fin (n i)) (Fin (n i)) (L i) :=
    (Algebra.TensorProduct.piRight A K K _).trans <| AlgEquiv.piCongrRight fun i ↦
      (Algebra.matrixCoeffBaseChangeAlgEquiv A K (Fin (n i)) (integralClosure A (L i))).trans
        (Algebra.IsPushout.equiv A K (integralClosure A (L i)) (L i)).mapMatrix
  refine ⟨((hΛ.baseChangeAlgEquiv K).symm.trans
    (Algebra.TensorProduct.baseChangeTowerAlgEquiv R A Λ K).symm).trans
      ((Algebra.TensorProduct.congr .refl e).trans E), fun x i ↦ ?_⟩
  ext j k
  simp [E, Algebra.IsPushout.equiv_tmul]

end Matrix

end TauCeti.IntegralOrder.IsOrder
