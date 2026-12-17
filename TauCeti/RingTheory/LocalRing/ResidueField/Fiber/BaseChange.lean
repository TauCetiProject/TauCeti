/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.Algebra.Regular.SMul
import TauCeti.Algebra.TensorProduct.Mul

/-! # Regularity on a residue-field fibre after base change -/

public section

open TensorProduct Algebra.TensorProduct

variable {A R B : Type*} [CommRing A] [CommRing R] [CommRing B] [Algebra A R] [Algebra A B]

/-- Let `B` and `R` be `A`-algebras and `p` a prime of `R`, lying over the prime
`p₀` of `A`. Then `1 ⊗ (1 ⊗ b)` is regular on `κ(p) ⊗[R] (R ⊗[A] B)` if and only if
`1 ⊗ b` is regular on `κ(p₀) ⊗[A] B`. -/
@[simp]
theorem Ideal.isSMulRegular_fiber_baseChange_iff (p : Ideal R) [p.IsPrime] {b : B} :
    IsSMulRegular (p.Fiber (R ⊗[A] B)) ((1 : p.ResidueField) ⊗ₜ[R] ((1 : R) ⊗ₜ[A] b)) ↔
    IsSMulRegular ((p.comap (algebraMap A R)).Fiber B)
      ((1 : (p.comap (algebraMap A R)).ResidueField) ⊗ₜ[A] b) := by
  let p₀ := p.comap (algebraMap A R)
  let ι : p₀.ResidueField →ₐ[A] p.ResidueField :=
    Ideal.ResidueField.mapₐ p₀ p (Algebra.ofId A R) rfl
  let := ι.toRingHom.toAlgebra
  have : IsScalarTower A p₀.ResidueField p.ResidueField :=
    .of_algebraMap_eq fun a ↦ (ι.commutes a).symm
  let e₀ := cancelBaseChange A p₀.ResidueField p.ResidueField p.ResidueField B
  let e₁ := cancelBaseChange A R p.ResidueField p.ResidueField B
  let e := e₀.trans e₁.symm
  let x : p₀.Fiber B := 1 ⊗ₜ[A] b
  have he : e (1 ⊗ₜ[p₀.ResidueField] x) =
      (1 : p.ResidueField) ⊗ₜ[R] ((1 : R) ⊗ₜ[A] b) := by
    apply e₁.injective
    simp only [e, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, e₀, e₁, x,
      cancelBaseChange_tmul, one_smul]
  rw [← he, TauCeti.isSMulRegular_map_iff e,
    Algebra.TensorProduct.isSMulRegular_one_tmul_iff_lTensor_mulLeft_injective,
    Module.FaithfullyFlat.lTensor_injective_iff_injective]
  have hx : (LinearMap.mulLeft p₀.ResidueField x : p₀.Fiber B → p₀.Fiber B) = (x * ·) :=
    funext (LinearMap.mulLeft_apply _ _)
  simpa only [IsSMulRegular, smul_eq_mul] using Iff.of_eq (congrArg Function.Injective hx)
