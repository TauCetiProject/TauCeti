/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PicardGroup

/-!
# Linear maps between invertible modules

For modules over a commutative semiring, the module of linear maps between two invertible modules
is invertible (`TauCeti.Module.Invertible.linearMap`), and an isomorphism `Θ : A ⊗ B' ≃ B ⊗ A'`
with `A` and `A'` invertible gives an isomorphism `Hom(A, B) ≃ Hom(A', B')`
(`LinearEquiv.homEquivOfTensorEquiv`): the image `φ'` of `φ` is the only linear map with
`Θ (a ⊗ φ' a') = φ a ⊗ a'` for all `a` and `a'` (`LinearEquiv.homEquivOfTensorEquiv_spec`,
`LinearEquiv.eq_homEquivOfTensorEquiv_apply`). On pure tensors, Mathlib's isomorphism
`Module.Invertible.rTensorEquiv` is computed by `LinearEquiv.rTensorEquiv_apply_tmul`.
-/

public section

open TensorProduct

variable {S A B A' B' : Type*} [CommSemiring S] [AddCommMonoid A] [Module S A] [AddCommMonoid B]
  [Module S B] [AddCommMonoid A'] [Module S A'] [AddCommMonoid B'] [Module S B']

/-- The module of linear maps between two invertible modules is invertible: it is `A^∨ ⊗ B`. -/
theorem TauCeti.Module.Invertible.linearMap [Module.Invertible S A] [Module.Invertible S B] :
    Module.Invertible S (A →ₗ[S] B) :=
  .congr (dualTensorHomEquiv S A B)

/-- For an isomorphism `e : A ⊗ B ≃ S`, the isomorphism `Module.Invertible.rTensorEquiv` given by
`e` sends `φ` to `φ ⊗ id_A`. -/
@[simp high] -- before the generated `rTensorEquiv_apply_apply`, which leaves a `liftAux`
theorem LinearEquiv.rTensorEquiv_apply_tmul (e : A ⊗[S] B ≃ₗ[S] S) (φ : A' →ₗ[S] B')
    (a' : A') (a : A) :
    Module.Invertible.rTensorEquiv A' B' e φ (a' ⊗ₜ a) = φ a' ⊗ₜ a :=
  LinearMap.rTensor_tmul A φ a a'

namespace LinearEquiv

variable [Module.Invertible S A] [Module.Invertible S A']

/-- An isomorphism `Θ : A ⊗ B' ≃ B ⊗ A'` with `A` and `A'` invertible gives an isomorphism
`Hom(A, B) ≃ Hom(A', B')`: the image `φ'` of `φ` is determined by `Θ (a ⊗ φ' a') = φ a ⊗ a'`
(`LinearEquiv.homEquivOfTensorEquiv_spec`). -/
noncomputable def homEquivOfTensorEquiv (Θ : A ⊗[S] B' ≃ₗ[S] B ⊗[S] A') :
    (A →ₗ[S] B) ≃ₗ[S] (A' →ₗ[S] B') :=
  (Module.Invertible.rTensorEquiv A B
      ((TensorProduct.comm S A' _).trans (Module.Invertible.linearEquiv S A'))).trans <|
    (LinearEquiv.arrowCongr (TensorProduct.comm S A A')
      (Θ.symm.trans (TensorProduct.comm S A B'))).trans
    (Module.Invertible.rTensorEquiv A' B'
      ((TensorProduct.comm S A _).trans (Module.Invertible.linearEquiv S A))).symm

/-- The defining property of `LinearEquiv.homEquivOfTensorEquiv`: for `A` and `A'` invertible,
the image `φ'` of `φ` satisfies `Θ (a ⊗ φ' a') = φ a ⊗ a'`. -/
@[simp]
theorem homEquivOfTensorEquiv_spec (Θ : A ⊗[S] B' ≃ₗ[S] B ⊗[S] A') (φ : A →ₗ[S] B) (a : A)
    (a' : A') : Θ (a ⊗ₜ Θ.homEquivOfTensorEquiv φ a') = φ a ⊗ₜ a' := by
  generalize hφ' : Θ.homEquivOfTensorEquiv φ = φ'
  -- By definition, `φ' ⊗ id_A` is `φ ⊗ id_{A'}` transported along `Θ` and the exchange of factors.
  rw [homEquivOfTensorEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_eq] at hφ'
  have h : TensorProduct.comm S A B' (Θ.symm (φ a ⊗ₜ a')) =
      TensorProduct.comm S A B' (a ⊗ₜ φ' a') := by
    simpa only [LinearEquiv.arrowCongr_apply, LinearEquiv.trans_apply, TensorProduct.comm_symm_tmul,
      rTensorEquiv_apply_tmul, TensorProduct.comm_tmul] using LinearMap.congr_fun hφ' (a' ⊗ₜ a)
  exact (Θ.symm_apply_eq.1 ((TensorProduct.comm S A B').injective h)).symm

/-- For `A` and `A'` invertible, a linear map `φ'` with `Θ (a ⊗ φ' a') = φ a ⊗ a'` for all `a`
and `a'` is the value of `LinearEquiv.homEquivOfTensorEquiv` at `φ`. -/
theorem eq_homEquivOfTensorEquiv_apply (Θ : A ⊗[S] B' ≃ₗ[S] B ⊗[S] A') {φ : A →ₗ[S] B}
    {φ' : A' →ₗ[S] B'} (h : ∀ a a', Θ (a ⊗ₜ φ' a') = φ a ⊗ₜ a') :
    φ' = Θ.homEquivOfTensorEquiv φ := by
  refine (Module.Invertible.rTensorEquiv A' B' ((TensorProduct.comm S A _).trans
    (Module.Invertible.linearEquiv S A))).injective (TensorProduct.ext' fun a' a ↦ ?_)
  have h' := Θ.injective ((h a a').trans (Θ.homEquivOfTensorEquiv_spec φ a a').symm)
  simpa only [rTensorEquiv_apply_tmul, TensorProduct.comm_tmul] using
    congrArg (TensorProduct.comm S A B') h'

end LinearEquiv
