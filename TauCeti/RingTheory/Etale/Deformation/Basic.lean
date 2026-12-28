/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.RingTheory.Smooth.Lifting

/-!
# Marked étale deformations

An `EtaleDeformation` packages an étale lift to `B` of a prescribed algebra over
`B ⧸ I`, together with an identification of the special fibre. The marking can be changed
without changing the lift. The special fibre of such a lift is étale, and conversely every étale
`B ⧸ I`-algebra has a marked étale deformation, for every ideal `I`
(`TauCeti.EtaleDeformation.nonempty`).

`AlgEquiv.reduceMap` sends maps of lifts to maps of the marked fibres; it is determined by its
values on the images of pure tensors (`AlgEquiv.reduceMap_eq_iff`). It preserves
identities and composition (`AlgEquiv.reduceMap_id` and `AlgEquiv.reduceMap_comp`) and
transports maps along changes of markings; `AlgEquiv.reduceEquiv` is its version for
isomorphisms of lifts. This makes it possible to impose compatibility
with prescribed fibre maps in a system of étale lifts. Maps from a lift to the reduction `C ⧸ I C`
of a `B`-algebra `C` are the maps from the marked fibre to `(B ⧸ I) ⊗[B] C`
(`TauCeti.EtaleDeformation.quotientHomEquiv`); on reductions of maps it is `AlgEquiv.reduceMap`.
See [Stacks Project, Tag 04D1](https://stacks.math.columbia.edu/tag/04D1).
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u

variable {B : Type u} [CommRing B]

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

variable (I) in
/-- **Existence of marked étale deformations.** Every étale `B ⧸ I`-algebra `D` has a marked
étale deformation, with lift in the universe of `B`. Nothing is assumed of the ideal `I`. The lift
is not unique: over `B = ℤ[t]` and `I = (t)`, both `B` and `B[1 / (1 - t)]` lift `ℤ`, and they are
not isomorphic as `B`-algebras. -/
@[stacks 04D1]
theorem nonempty (D : Type*) [CommRing D] [Algebra (B ⧸ I) D] [Algebra.Etale (B ⧸ I) D] :
    Nonempty (EtaleDeformation.{u, _, u} I D) := by
  obtain ⟨E, _, _, _, ⟨e⟩⟩ := Algebra.Etale.exists_tensorProduct_algEquiv_of_surjective B (B ⧸ I) D
    Ideal.Quotient.mk_surjective
  exact ⟨⟨E, e⟩⟩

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

/-- The reduction of `f`, transported along the markings, is the map `g` exactly when `g` and `f`
correspond on the images of pure tensors under the markings. -/
theorem reduceMap_eq_iff {e₁ : A ⊗[B] E₁ ≃ₐ[A] D₁} {e₂ : A ⊗[B] E₂ ≃ₐ[A] D₂} {f : E₁ →ₐ[B] E₂}
    {g : D₁ →ₐ[A] D₂} :
    e₁.reduceMap e₂ f = g ↔ ∀ a x, e₂ (a ⊗ₜ f x) = g (e₁ (a ⊗ₜ x)) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl a x
    simp
  · ext d
    obtain ⟨t, rfl⟩ := e₁.surjective d
    rw [reduceMap_apply, symm_apply_apply]
    induction t using TensorProduct.inductionOn with
    | tmul a x => simpa using h a x
    | add t t' ht ht' => simp only [map_add, ht, ht']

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

section ReduceEquiv

variable {E₃ D₃ : Type*} [Semiring E₃] [Algebra B E₃] [Semiring D₃] [Algebra A D₃]

/-- Base change a `B`-algebra isomorphism `f` to `A` and transport it along the source and
target markings `e₁` and `e₂`: the isomorphism whose underlying map is `e₁.reduceMap e₂ f`
(`AlgEquiv.toAlgHom_reduceEquiv`). -/
def reduceEquiv (e₁ : A ⊗[B] E₁ ≃ₐ[A] D₁) (e₂ : A ⊗[B] E₂ ≃ₐ[A] D₂) (f : E₁ ≃ₐ[B] E₂) :
    D₁ ≃ₐ[A] D₂ :=
  e₁.symm.trans ((Algebra.TensorProduct.congr AlgEquiv.refl f).trans e₂)

/-- On an element `x`, use the inverse source marking, the base-changed isomorphism `f`,
and then the target marking. -/
@[simp]
theorem reduceEquiv_apply (e₁ : A ⊗[B] E₁ ≃ₐ[A] D₁) (e₂ : A ⊗[B] E₂ ≃ₐ[A] D₂)
    (f : E₁ ≃ₐ[B] E₂) (x : D₁) :
    e₁.reduceEquiv e₂ f x = e₂ (Algebra.TensorProduct.lTensor (S := A) A f (e₁.symm x)) := by
  simp [reduceEquiv, Algebra.TensorProduct.congr_apply]

/-- The underlying map of `reduceEquiv` is `reduceMap`. -/
@[simp]
theorem toAlgHom_reduceEquiv (e₁ : A ⊗[B] E₁ ≃ₐ[A] D₁) (e₂ : A ⊗[B] E₂ ≃ₐ[A] D₂)
    (f : E₁ ≃ₐ[B] E₂) : (e₁.reduceEquiv e₂ f : D₁ →ₐ[A] D₂) = e₁.reduceMap e₂ f := by
  ext x
  rw [coe_toAlgHom, reduceEquiv_apply, reduceMap_apply]

/-- With the same marking on both sides, the identity isomorphism reduces to the identity. -/
@[simp]
theorem reduceEquiv_refl (e : A ⊗[B] E₁ ≃ₐ[A] D₁) :
    e.reduceEquiv e AlgEquiv.refl = AlgEquiv.refl := by
  ext x
  simp

/-- The inverse of a reduced isomorphism is the reduction of the inverse. -/
@[simp]
theorem reduceEquiv_symm (e₁ : A ⊗[B] E₁ ≃ₐ[A] D₁) (e₂ : A ⊗[B] E₂ ≃ₐ[A] D₂)
    (f : E₁ ≃ₐ[B] E₂) : (e₁.reduceEquiv e₂ f).symm = e₂.reduceEquiv e₁ f.symm := by
  ext x
  simp [reduceEquiv]

/-- Reduction commutes with composition of isomorphisms when the intermediate marking agrees. -/
theorem reduceEquiv_trans (e₁ : A ⊗[B] E₁ ≃ₐ[A] D₁) (e₂ : A ⊗[B] E₂ ≃ₐ[A] D₂)
    (e₃ : A ⊗[B] E₃ ≃ₐ[A] D₃) (f : E₁ ≃ₐ[B] E₂) (g : E₂ ≃ₐ[B] E₃) :
    e₁.reduceEquiv e₃ (f.trans g) = (e₁.reduceEquiv e₂ f).trans (e₂.reduceEquiv e₃ g) := by
  ext x
  obtain ⟨t, rfl⟩ := e₁.surjective x
  induction t using TensorProduct.inductionOn with
  | tmul a y => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']

end ReduceEquiv

end AlgEquiv

namespace TauCeti.EtaleDeformation

variable {B : Type*} [CommRing B] {I : Ideal B} {D : Type*} [CommRing D] [Algebra (B ⧸ I) D]
  (L : EtaleDeformation I D) (C : Type*) [CommRing C] [Algebra B C]

/-- For a `B`-algebra `C`, the bijection between `B`-algebra maps from the lift of `L` to the
reduction `C ⧸ I C` and `B ⧸ I`-algebra maps `D → (B ⧸ I) ⊗[B] C`, by base change along `B → B ⧸ I`
followed by the marking. The reduction of a map `h` to `C` goes to `reduceMap h`
(`TauCeti.EtaleDeformation.quotientHomEquiv_mkₐ_comp`). -/
noncomputable def quotientHomEquiv :
    (L.carrier →ₐ[B] C ⧸ I.map (algebraMap B C)) ≃ (D →ₐ[B ⧸ I] (B ⧸ I) ⊗[B] C) :=
  (AlgEquiv.refl.arrowCongr
      ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor C I).restrictScalars B)).trans <|
    (Algebra.TensorProduct.liftEquivRight B (B ⧸ I) L.carrier ((B ⧸ I) ⊗[B] C)).trans <|
    L.marking.arrowCongr AlgEquiv.refl

/-- The map of fibres corresponding to `φ : E → C ⧸ I C`, on the image of `b ⊗ x` under the
marking. -/
@[simp]
theorem quotientHomEquiv_marking_tmul (φ : L.carrier →ₐ[B] C ⧸ I.map (algebraMap B C))
    (b : B ⧸ I) (x : L.carrier) :
    L.quotientHomEquiv C φ (L.marking (b ⊗ₜ x)) =
      b ⊗ₜ[B] 1 * Algebra.TensorProduct.quotIdealMapEquivQuotTensor C I (φ x) := by
  simp [quotientHomEquiv]

/-- On the reduction of a map `h : E → C` modulo `I C`, `quotientHomEquiv` is `reduceMap h`. -/
@[simp]
theorem quotientHomEquiv_mkₐ_comp (h : L.carrier →ₐ[B] C) :
    L.quotientHomEquiv C ((Ideal.Quotient.mkₐ B (I.map (algebraMap B C))).comp h) =
      L.marking.reduceMap AlgEquiv.refl h := by
  ext d
  obtain ⟨t, rfl⟩ := L.marking.surjective d
  induction t using TensorProduct.inductionOn with
  | tmul b x => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']

end TauCeti.EtaleDeformation
