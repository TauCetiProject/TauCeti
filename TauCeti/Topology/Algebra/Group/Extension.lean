/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupExtension.Defs
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Extension
import Mathlib.Topology.Maps.Strict.Group

/-!
# Short exact sequences of topological groups

This file adds to Mathlib's `TopologicalGroup.IsSES` a criterion for compact groups, the change of
the last term along an isomorphism, and the identification of the first term with a kernel. It
also forgets a short exact sequence of topological groups to the underlying extension of abstract
groups, so that the theory of `GroupExtension`, such as its splittings, applies to it.

## Main definitions

* `TopologicalGroup.IsSES.kerEquiv`: the isomorphism of the first term with the kernel of the second
  homomorphism.
* `TopologicalGroup.IsSES.toGroupExtension`: the underlying extension of abstract groups.

## Main results

* `TopologicalGroup.IsSES.of_compactSpace`: for continuous homomorphisms of compact Hausdorff
  groups, exactness as abstract groups suffices.
* `TopologicalGroup.IsSES.comp_continuousMulEquiv`: the last term may be replaced by an isomorphic
  group.
-/

public section

namespace TopologicalGroup.IsSES

variable {A B C : Type*} [Group A] [Group B] [Group C] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace C]

/-- Continuous homomorphisms `A → B → C` of compact Hausdorff groups which form a short exact
sequence of abstract groups form a short exact sequence of topological groups. -/
theorem of_compactSpace [CompactSpace A] [CompactSpace B] [T2Space B] [T2Space C]
    [ContinuousMul B] {φ : A →ₜ* B} {ψ : B →ₜ* C} (hφ : Function.Injective φ)
    (hψ : Function.Surjective ψ) (h : Function.MulExact φ ψ) :
    IsSES φ.toMonoidHom ψ.toMonoidHom where
  isClosedEmbedding := φ.continuous.isClosedEmbedding hφ
  isOpenQuotientMap := MonoidHom.isOpenQuotientMap_of_isQuotientMap
    (φ := ψ.toMonoidHom) (ψ.continuous.isClosedMap.isQuotientMap ψ.continuous hψ)
  mulExact := h

variable {φ : A →* B} {ψ : B →* C}

/-- The last term of a short exact sequence may be replaced by an isomorphic group. -/
theorem comp_continuousMulEquiv {D : Type*} [Group D] [TopologicalSpace D] (h : IsSES φ ψ)
    (e : C ≃ₜ* D) : IsSES φ (e.toMulEquiv.toMonoidHom.comp ψ) where
  isClosedEmbedding := h.isClosedEmbedding
  isOpenQuotientMap := e.toHomeomorph.isOpenQuotientMap.comp h.isOpenQuotientMap
  mulExact b := (map_eq_one_iff e e.injective).trans (h.mulExact b)

/-- The first term of a short exact sequence is isomorphic to the kernel of the second
homomorphism. -/
noncomputable def kerEquiv (h : IsSES φ ψ) : A ≃ₜ* ψ.ker :=
  let f : A →* ψ.ker := φ.codRestrict ψ.ker fun a ↦ (h.mulExact (φ a)).2 ⟨a, rfl⟩
  have hf : Topology.IsEmbedding f :=
    h.isClosedEmbedding.isEmbedding.codRestrict (ψ.ker : Set B) fun a ↦ (f a).property
  { hf.toHomeomorphOfSurjective fun b ↦ ((h.mulExact b).1 b.property).imp fun _ ↦ Subtype.ext with
    map_mul' := map_mul f }

@[simp]
theorem coe_kerEquiv (h : IsSES φ ψ) (a : A) : (h.kerEquiv a : B) = φ a :=
  (rfl)

@[simp]
theorem map_kerEquiv_symm (h : IsSES φ ψ) (b : ψ.ker) : φ (h.kerEquiv.symm b) = b := by
  rw [← h.coe_kerEquiv, ContinuousMulEquiv.apply_symm_apply]

/-- The extension of abstract groups underlying a short exact sequence of topological groups. -/
def toGroupExtension (h : IsSES φ ψ) : GroupExtension A B C where
  inl := φ
  rightHom := ψ
  inl_injective := h.isClosedEmbedding.injective
  range_inl_eq_ker_rightHom := by
    ext b
    exact (h.mulExact b).symm
  rightHom_surjective := h.isOpenQuotientMap.surjective

@[simp]
theorem toGroupExtension_inl (h : IsSES φ ψ) : h.toGroupExtension.inl = φ :=
  (rfl)

@[simp]
theorem toGroupExtension_rightHom (h : IsSES φ ψ) : h.toGroupExtension.rightHom = ψ :=
  (rfl)

end TopologicalGroup.IsSES
