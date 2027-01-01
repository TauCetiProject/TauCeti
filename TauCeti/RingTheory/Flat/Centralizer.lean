/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.RingTheory.Flat.IsBaseChange
import TauCeti.RingTheory.TensorProduct.AlgEquiv

/-!
# Centralizers commute with flat base change

Let `S` be a commutative flat algebra over a commutative ring `R`, and let the `S`-algebra `B` be
the base change of the `R`-algebra `A`. The centralizer of an element `x` of `A` is the kernel of
the linear map `y ↦ x * y - y * x`, so the centralizer of the image of `x` in `B` is its base
change. An isomorphism between the centralizers of elements of two algebras over `R` therefore
extends to an isomorphism between the centralizers of their images in the base changes.

## Main definitions

* `IsBaseChange.centralizerSingletonAlgEquiv`: the extension to the base changes of an isomorphism
  between the centralizers of an element of `A` and of an element of `A'`.

## Main results

* `IsBaseChange.centralizerMap_singleton`: along a flat ring map, centralizers of elements in an
  algebra commute with base change.
* `IsBaseChange.exists_linearMap_eq_centralizerSingletonAlgEquiv`: over a field, the extension of an
  isomorphism of centralizers is the restriction of a linear map between the base changes.
-/

public section

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]

/-- **Centralizers commute with flat base change.** Let `S` be flat over `R` and let the
`R`-algebra homomorphism `f : A → B` exhibit the `S`-algebra `B` as the base change of `A`. Then the
centralizer of `f x` in `B` is the base change of the centralizer of `x` in `A`. -/
theorem IsBaseChange.centralizerMap_singleton {A B : Type*} [Ring A] [Algebra R A] [Ring B]
    [Algebra R B] [Algebra S B] [IsScalarTower R S B] [Module.Flat R S] {f : A →ₐ[R] B}
    (hf : IsBaseChange S f.toLinearMap) (x : A) :
    IsBaseChange S (f.centralizerMap S (Set.image_singleton (a := x)).ge).toLinearMap := by
  -- the centralizer of `z` is the kernel of `y ↦ z * y - y * z`
  have hR : Function.Exact (Subalgebra.centralizer R {x}).val.toLinearMap
      (LinearMap.mulLeft R x - LinearMap.mulRight R x) := fun y ↦ by
    simp [Subalgebra.mem_centralizer_singleton_iff, sub_eq_zero, commute_iff_eq]
  have hS : Function.Exact (Subalgebra.centralizer S {f x}).val.toLinearMap
      (LinearMap.mulLeft S (f x) - LinearMap.mulRight S (f x)) := fun y ↦ by
    simp [Subalgebra.mem_centralizer_singleton_iff, sub_eq_zero, commute_iff_eq]
  exact .of_left_exact S _ _ _ (LinearMap.ext fun _ ↦ by simp) (LinearMap.ext fun _ ↦ by simp)
    hf hf hR Subtype.val_injective hS Subtype.val_injective

variable {S} {A B A' B' : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Algebra S B]
  [IsScalarTower R S B] [Ring A'] [Algebra R A'] [Ring B'] [Algebra R B'] [Algebra S B']
  [IsScalarTower R S B'] [Module.Flat R S] {φ : A →ₐ[R] B} {φ' : A' →ₐ[R] B'}
  (hφ : IsBaseChange S φ.toLinearMap) (hφ' : IsBaseChange S φ'.toLinearMap) {x : A} {x' : A'}
  (e : Subalgebra.centralizer R {x} ≃ₐ[R] Subalgebra.centralizer R {x'})

/-- **Extension of scalars for isomorphisms of centralizers.** Let `S` be flat over `R`, and let the
`S`-algebras `B` and `B'` be the base changes of `A` and `A'` by `φ` and `φ'`. An isomorphism over
`R` from the centralizer of `x ∈ A` to the one of `x' ∈ A'` extends to an isomorphism over `S` from
the centralizer of `φ x` to the one of `φ' x'`. -/
noncomputable def IsBaseChange.centralizerSingletonAlgEquiv :
    Subalgebra.centralizer S {φ x} ≃ₐ[S] Subalgebra.centralizer S {φ' x'} :=
  (hφ.centralizerMap_singleton S x).algEquiv.symm.trans <|
    (Algebra.TensorProduct.congr .refl e).trans (hφ'.centralizerMap_singleton S x').algEquiv

@[simp]
theorem IsBaseChange.centralizerSingletonAlgEquiv_centralizerMap
    (c : Subalgebra.centralizer R {x}) :
    hφ.centralizerSingletonAlgEquiv hφ' e (φ.centralizerMap S Set.image_singleton.ge c) =
      φ'.centralizerMap S Set.image_singleton.ge (e c) := by
  simp [IsBaseChange.centralizerSingletonAlgEquiv]

@[simp]
theorem IsBaseChange.centralizerSingletonAlgEquiv_symm :
    (hφ.centralizerSingletonAlgEquiv hφ' e).symm = hφ'.centralizerSingletonAlgEquiv hφ e.symm :=
  (rfl)

/-- If the isomorphism `e` between the centralizers is the restriction of a linear map `L : A → A'`,
then its extension to the base changes is the restriction of the extension of `L`. -/
theorem IsBaseChange.coe_centralizerSingletonAlgEquiv_apply (L : A →ₗ[R] A')
    (hL : ∀ c : Subalgebra.centralizer R {x}, L c = e c) (c : Subalgebra.centralizer S {φ x}) :
    (hφ.centralizerSingletonAlgEquiv hφ' e c : B') = hφ.lift (φ'.toLinearMap ∘ₗ L) (c : B) := by
  refine LinearMap.congr_fun ((hφ.centralizerMap_singleton S x).algHom_ext
    ((Subalgebra.val _).toLinearMap ∘ₗ (hφ.centralizerSingletonAlgEquiv hφ' e).toLinearMap)
    (hφ.lift (φ'.toLinearMap ∘ₗ L) ∘ₗ (Subalgebra.val _).toLinearMap) fun c ↦ ?_) c
  have h := hφ.lift_eq (φ'.toLinearMap ∘ₗ L) (c : A)
  simp_all

/-- Over a field, the extension to the base changes of an isomorphism between the centralizers of
`x ∈ A` and of `x' ∈ A'` is the restriction of a linear map between the base changes. -/
theorem IsBaseChange.exists_linearMap_eq_centralizerSingletonAlgEquiv {K : Type*} [Field K]
    [Algebra K S] [Algebra K A] [Algebra K B] [IsScalarTower K S B] [Algebra K A'] [Algebra K B']
    [IsScalarTower K S B'] {φ : A →ₐ[K] B} {φ' : A' →ₐ[K] B'} (hφ : IsBaseChange S φ.toLinearMap)
    (hφ' : IsBaseChange S φ'.toLinearMap) {x : A} {x' : A'}
    (e : Subalgebra.centralizer K {x} ≃ₐ[K] Subalgebra.centralizer K {x'}) :
    ∃ L : B →ₗ[S] B', ∀ c, (hφ.centralizerSingletonAlgEquiv hφ' e c : B') = L c := by
  obtain ⟨L, hL⟩ := LinearMap.exists_extend (p := (Subalgebra.centralizer K {x}).toSubmodule)
    ((Subalgebra.val _).toLinearMap ∘ₗ e.toLinearMap)
  exact ⟨_, hφ.coe_centralizerSingletonAlgEquiv_apply hφ' e L (LinearMap.congr_fun hL)⟩
