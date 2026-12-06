/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic

/-!
# Marked étale deformations

An `EtaleDeformation` packages an étale lift to `B` of a prescribed algebra over
`B ⧸ I`, together with an identification of the special fibre. The marking can be changed
without changing the lift. The special fibre of such a lift is étale.

`AlgEquiv.reduceMap` sends maps of lifts to maps of the marked fibres. It preserves
identities and composition (`AlgEquiv.reduceMap_id` and `AlgEquiv.reduceMap_comp`) and
transports maps along changes of markings. This makes it possible to impose compatibility
with prescribed fibre maps in a system of étale lifts.
See [Stacks Project, Tag 04D1](https://stacks.math.columbia.edu/tag/04D1).
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {B : Type*} [CommRing B]

/-- A marked étale deformation of a `B ⧸ I`-algebra `D` is an étale `B`-algebra
with a specified `B ⧸ I`-algebra equivalence from its base change to `D`.
See [Stacks Project, Tag 04D1](https://stacks.math.columbia.edu/tag/04D1). -/
structure EtaleDeformation (I : Ideal B) (D : Type*) [CommRing D] [Algebra (B ⧸ I) D] where
  /-- The carrier of the étale lift. -/
  carrier : Type*
  [instCommRing : CommRing carrier]
  [instAlgebra : Algebra B carrier]
  [instEtale : Algebra.Etale B carrier]
  /-- The marking identifies the base change of the lift with the prescribed fibre `D`. -/
  marking : (B ⧸ I) ⊗[B] carrier ≃ₐ[B ⧸ I] D

namespace EtaleDeformation

attribute [instance] instCommRing instAlgebra instEtale

variable {I : Ideal B}

/-- The marked special fibre `D` of an étale deformation is étale over `B ⧸ I`. -/
theorem etale_fiber {D : Type*} [CommRing D] [Algebra (B ⧸ I) D]
    (X : EtaleDeformation I D) : Algebra.Etale (B ⧸ I) D :=
  Algebra.Etale.of_equiv X.marking

/-- Change the prescribed fibre of an étale deformation along an equivalence `e`,
keeping the same lift and its `B`-algebra structure. -/
abbrev remark {D D' : Type*} [CommRing D] [CommRing D']
    [Algebra (B ⧸ I) D] [Algebra (B ⧸ I) D']
    (X : EtaleDeformation I D) (e : D ≃ₐ[B ⧸ I] D') : EtaleDeformation I D' where
  carrier := X.carrier
  marking := X.marking.trans e

/-- The marking after `remark` is the old marking followed by `e`. -/
@[simp]
theorem remark_marking {D D' : Type*} [CommRing D] [CommRing D']
    [Algebra (B ⧸ I) D] [Algebra (B ⧸ I) D']
    (X : EtaleDeformation I D) (e : D ≃ₐ[B ⧸ I] D') :
    (X.remark e).marking = X.marking.trans e :=
  rfl

end EtaleDeformation

end TauCeti

namespace AlgEquiv

variable {B A : Type*} [CommSemiring B] [CommSemiring A] [Algebra B A]
  {E₁ E₂ : Type*} [Semiring E₁] [Semiring E₂] [Algebra B E₁] [Algebra B E₂]
  {D₁ D₂ : Type*} [Semiring D₁] [Semiring D₂] [Algebra A D₁] [Algebra A D₂]

/-- Base change a `B`-algebra map `f` to `A` and transport it along the source and
target markings `e₁` and `e₂`. For `A = B ⧸ I` this is reduction modulo `I`. -/
def reduceMap (e₁ : A ⊗[B] E₁ ≃ₐ[A] D₁) (e₂ : A ⊗[B] E₂ ≃ₐ[A] D₂) (f : E₁ →ₐ[B] E₂) : D₁ →ₐ[A] D₂ :=
  e₁.arrowCongr e₂ (Algebra.TensorProduct.lTensor A f)

/-- On an element `x`, use the inverse source marking, the base-changed map `f`,
and then the target marking. -/
@[simp]
theorem reduceMap_apply (e₁ : A ⊗[B] E₁ ≃ₐ[A] D₁)
    (e₂ : A ⊗[B] E₂ ≃ₐ[A] D₂) (f : E₁ →ₐ[B] E₂) (x : D₁) :
    e₁.reduceMap e₂ f x = e₂ (Algebra.TensorProduct.lTensor (S := A) A f (e₁.symm x)) := by
  rw [reduceMap]
  simp only [arrowCongr_apply, AlgHom.comp_apply, coe_toAlgHom]

/-- With the same marking on both sides, the identity map reduces to the identity. -/
@[simp]
theorem reduceMap_id (e : A ⊗[B] E₁ ≃ₐ[A] D₁) :
    e.reduceMap e (AlgHom.id B E₁) = AlgHom.id A D₁ := by
  ext x
  simp only [reduceMap_apply, Algebra.TensorProduct.map_id, AlgHom.id_apply, apply_symm_apply]

/-- Reduction commutes with composition when the intermediate marking agrees. -/
theorem reduceMap_comp {E₃ D₃ : Type*} [Semiring E₃] [Algebra B E₃]
    [Semiring D₃] [Algebra A D₃]
    (e₁ : A ⊗[B] E₁ ≃ₐ[A] D₁) (e₂ : A ⊗[B] E₂ ≃ₐ[A] D₂)
    (e₃ : A ⊗[B] E₃ ≃ₐ[A] D₃) (f : E₁ →ₐ[B] E₂) (g : E₂ →ₐ[B] E₃) :
    e₁.reduceMap e₃ (g.comp f) = (e₂.reduceMap e₃ g).comp (e₁.reduceMap e₂ f) := by
  rw [reduceMap, reduceMap, reduceMap]
  simp only [Algebra.TensorProduct.map_id_comp]
  exact arrowCongr_comp e₁ e₂ e₃ _ _

/-- Changing the source marking along `e` precomposes the reduced map with `e.symm`. -/
@[simp]
theorem reduceMap_trans_left {D₁' : Type*} [Semiring D₁'] [Algebra A D₁']
    (e₁ : A ⊗[B] E₁ ≃ₐ[A] D₁) (e : D₁ ≃ₐ[A] D₁')
    (e₂ : A ⊗[B] E₂ ≃ₐ[A] D₂) (f : E₁ →ₐ[B] E₂) :
    (e₁.trans e).reduceMap e₂ f = (e₁.reduceMap e₂ f).comp e.symm.toAlgHom := by
  ext x
  simp only [reduceMap_apply, AlgHom.comp_apply, coe_toAlgHom, symm_trans_apply]

/-- Changing the target marking along `e` postcomposes the reduced map with `e`. -/
@[simp]
theorem reduceMap_trans_right {D₂' : Type*} [Semiring D₂'] [Algebra A D₂']
    (e₁ : A ⊗[B] E₁ ≃ₐ[A] D₁) (e₂ : A ⊗[B] E₂ ≃ₐ[A] D₂)
    (e : D₂ ≃ₐ[A] D₂') (f : E₁ →ₐ[B] E₂) :
    e₁.reduceMap (e₂.trans e) f = e.toAlgHom.comp (e₁.reduceMap e₂ f) := by
  ext x
  simp only [reduceMap_apply, AlgHom.comp_apply, coe_toAlgHom, trans_apply]

end AlgEquiv
