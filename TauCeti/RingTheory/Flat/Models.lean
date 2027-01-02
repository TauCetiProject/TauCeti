/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.RingTheory.RingHom.PreIndSpreads

import TauCeti.RingTheory.Extension.Presentation.Models
import TauCeti.RingTheory.Flat.CoefficientDescent

/-!
# Finitely generated models of flat finitely presented algebras

Let `A` be an `R`-algebra. A flat `A`-algebra `B` of finite presentation is the base change
`A ⊗[A₀] B₀` of a flat `A₀`-algebra `B₀` of finite presentation, for a finitely generated
`R`-subalgebra `A₀` of `A`, and the model `B₀` can be chosen such that its image in `B` contains a
given finite set (`Module.Flat.exists_subalgebra_fg_of_finitePresentation`). The finitely
presented algebra `B` first descends to some `B₁` over a finitely generated, hence Noetherian,
subring `A₁ ⊆ A` (`Algebra.FinitePresentation.exists_subalgebra_fg_isPushout_and_subset_range`).
Flatness of `A ⊗[A₁] B₁` over `A` then descends to `A₂ ⊗[A₁] B₁` over a finitely generated
`A₁`-subalgebra `A₂ ⊆ A` (`Module.Flat.exists_fg_forall_flat_baseChange`), and `A₂` is a finitely
generated ring. Base change along `A₂ ⊆ R[A₂]` gives the model over an `R`-subalgebra. The
statement is the analogue for flat algebras of finite presentation of Mathlib's
`Algebra.Smooth.exists_subalgebra_fg` (Judith Ludwig and Christian Merten).

For `R = ℤ` this is the input that
`RingHom.IsStableUnderBaseChange.preIndSpreads_of_exists_finiteType` needs: flat
ring maps of finite presentation out of a small filtered colimit of commutative rings are pushouts
of such maps out of some stage (`RingHom.preIndSpreads_flat_and_finitePresentation`). This is the
ring-level step of the inheritance of flatness by a finite stage of a cofiltered limit of schemes
(Stacks, Lemma 32.8.7 (04AI)).

Conversely, a flat model `B₀` over `A₀` of an `A`-algebra `B` gives models over all rings `A₁` with
`A₀ → A₁ ⊆ A`, which are subalgebras of `B`: as `B₀` is flat, `A₁ ⊗[A₀] B₀` embeds in
`A ⊗[A₀] B₀ ≃ B` (`Module.Flat.exists_subalgebra_toSubmodule_eq_span`).

## Main results

* `Module.Flat.exists_subalgebra_fg_of_finitePresentation`: models of flat finitely presented
  algebras over finitely generated subalgebras, with a given finite set of elements in the image of
  the model.
* `Module.Flat.exists_subalgebra_toSubmodule_eq_span`: for a flat model `B₀` of `B` over `A₀`, the
  subalgebra `A₁ ⊗[A₀] B₀` of `B` over a ring `A₁` between `A₀` and `A`, with explicit generators.
* `RingHom.preIndSpreads_flat_and_finitePresentation`: flat ring maps of finite presentation
  spread out of filtered colimits.

## References

* [Stacks Project, Lemma 32.8.7 (04AI)](https://stacks.math.columbia.edu/tag/04AI)
-/

public section

universe u

open TensorProduct

namespace Module.Flat

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The case `R = ℤ` of `Module.Flat.exists_subalgebra_fg_of_finitePresentation`. -/
private theorem exists_subalgebra_fg_of_finitePresentation_int (A : Type u) (B : Type*)
    [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B] [Algebra.FinitePresentation A B]
    (s : Finset B) :
    ∃ (A₀ : Subalgebra ℤ A) (B₀ : Type u) (_ : CommRing B₀) (_ : Algebra A₀ B₀)
      (e : B ≃ₐ[A] A ⊗[A₀] B₀), A₀.FG ∧ Module.Flat A₀ B₀ ∧ Algebra.FinitePresentation A₀ B₀ ∧
        ∀ x ∈ s, ∃ b, e x = 1 ⊗ₜ b := by
  -- A finitely presented model `B₁` over a Noetherian subring `A₁`.
  obtain ⟨A₁, B₁, _, _, _, _, hA₁, _, _, hs⟩ :=
    Algebra.FinitePresentation.exists_subalgebra_fg_isPushout_and_subset_range ℤ A B s
  have : IsNoetherianRing A₁ := isNoetherianRing_of_fg hA₁
  let e : A ⊗[A₁] B₁ ≃ₐ[A] B := Algebra.IsPushout.equiv A₁ A B₁ B
  have : Module.Flat A ((A ⊗[A₁] B₁) ⊗[B₁] B₁) := Module.Flat.of_linearEquiv
    ((AlgebraTensorModule.rid B₁ (A ⊗[A₁] B₁) (A ⊗[A₁] B₁)).restrictScalars A ≪≫ₗ
      e.toLinearEquiv)
  -- Flatness of `A ⊗[A₁] B₁` descends to a finitely generated `A₁`-subalgebra `A₂`.
  obtain ⟨A₂, hA₂, hflat⟩ := exists_fg_forall_flat_baseChange
    (R := A₁) (S := B₁) (M := B₁) (B := A)
  have := hflat A₂ le_rfl
  have hflat₂ : Module.Flat A₂ (A₂ ⊗[A₁] B₁) := Module.Flat.of_linearEquiv
    ((AlgebraTensorModule.rid B₁ (A₂ ⊗[A₁] B₁) (A₂ ⊗[A₁] B₁)).restrictScalars A₂).symm
  have : Algebra.FiniteType ℤ A₂ := .trans (S := A₁) ((Subalgebra.fg_iff_finiteType _).mp hA₁)
    ((Subalgebra.fg_iff_finiteType _).mp hA₂)
  let e₂ : B ≃ₐ[A] A ⊗[A₂] (A₂ ⊗[A₁] B₁) :=
    e.symm.trans (Algebra.TensorProduct.cancelBaseChange A₁ A₂ A A B₁).symm
  have he₂ (x : B) (hx : x ∈ s) : ∃ b, e₂ x = 1 ⊗ₜ b := by
    obtain ⟨b, rfl⟩ := hs hx
    exact ⟨1 ⊗ₜ b, by simp [e₂, e, Algebra.IsPushout.equiv_symm_algebraMap_right]⟩
  -- The subring `A₂.restrictScalars ℤ` has the same elements as `A₂`.
  exact ⟨A₂.restrictScalars ℤ, A₂ ⊗[A₁] B₁, inferInstance, inferInstanceAs (Algebra A₂ _), e₂,
    (Subalgebra.fg_iff_finiteType _).mpr this, hflat₂,
    inferInstanceAs (Algebra.FinitePresentation A₂ _), he₂⟩

/-- Let `A` be an `R`-algebra. A flat `A`-algebra `B` of finite presentation is, up to
`A`-isomorphism, the base change `A ⊗[A₀] B₀` of a flat `A₀`-algebra `B₀` of finite presentation
over a finitely generated `R`-subalgebra `A₀` of `A`. Given a finite set `s` of elements of
`B`, the model can be chosen such that `s` lies in the image of `B₀`. -/
theorem exists_subalgebra_fg_of_finitePresentation (R : Type*) [CommRing R] (A : Type u)
    (B : Type*) [CommRing A] [CommRing B] [Algebra R A] [Algebra A B] [Module.Flat A B]
    [Algebra.FinitePresentation A B] (s : Finset B) :
    ∃ (A₀ : Subalgebra R A) (B₀ : Type u) (_ : CommRing B₀) (_ : Algebra A₀ B₀)
      (e : B ≃ₐ[A] A ⊗[A₀] B₀), A₀.FG ∧ Module.Flat A₀ B₀ ∧ Algebra.FinitePresentation A₀ B₀ ∧
        ∀ x ∈ s, ∃ b, e x = 1 ⊗ₜ b := by
  obtain ⟨A₁, B₁, _, _, e, ⟨t, ht⟩, _, _, he⟩ :=
    exists_subalgebra_fg_of_finitePresentation_int A B s
  -- Extend the scalars of the model from `A₁ = ℤ[t]` to `A₀ = R[t]`.
  let A₀ : Subalgebra R A := Algebra.adjoin R t
  have hle : A₁ ≤ A₀.restrictScalars ℤ :=
    ht ▸ Algebra.adjoin_le (Algebra.subset_adjoin (R := R))
  let : Algebra A₁ A₀ := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower A₁ A₀ A := .of_algebraMap_eq fun _ ↦ rfl
  refine ⟨A₀, A₀ ⊗[A₁] B₁, inferInstance, inferInstance,
    e.trans (Algebra.TensorProduct.cancelBaseChange A₁ A₀ A A B₁).symm, ⟨t, rfl⟩, inferInstance,
    inferInstance, fun x hx ↦ ?_⟩
  obtain ⟨b, hb⟩ := he x hx
  exact ⟨1 ⊗ₜ b, by simp [hb]⟩

/-- Let `A₀ → A₁ → A` be ring homomorphisms with `A₁ → A` injective, and let the `A`-algebra `B` be
the base change of a flat `A₀`-algebra `B₀`. The `A₁`-span of the image of `B₀` is a subalgebra of
`B` isomorphic to `A₁ ⊗[A₀] B₀`, and it is spanned by the image of any set that spans `B₀`. -/
theorem exists_subalgebra_toSubmodule_eq_span {A₀ A₁ A B₀ B : Type*} [CommRing A₀] [CommRing A₁]
    [CommRing A] [Algebra A₀ A₁] [Algebra A₀ A] [Algebra A₁ A] [IsScalarTower A₀ A₁ A]
    [FaithfulSMul A₁ A] [Ring B₀] [Algebra A₀ B₀] [Module.Flat A₀ B₀] [Ring B] [Algebra A B]
    [Algebra A₁ B] [IsScalarTower A₁ A B] (e : B ≃ₐ[A] A ⊗[A₀] B₀) {s : Set B₀}
    (hs : Submodule.span A₀ s = ⊤) :
    ∃ B₁ : Subalgebra A₁ B, Nonempty (A₁ ⊗[A₀] B₀ ≃ₐ[A₁] B₁) ∧
      B₁.toSubmodule = Submodule.span A₁ ((fun x ↦ e.symm (1 ⊗ₜ x)) '' s) := by
  let β₀ : A₁ ⊗[A₀] B₀ →ₐ[A₁] A ⊗[A₀] B₀ :=
    Algebra.TensorProduct.map (Algebra.ofId A₁ A) (.id A₀ B₀)
  -- As an `A₀`-linear map, `β₀` is by definition `rTensor B₀` of the homomorphism `A₁ → A`.
  have hβ₀ : Function.Injective β₀ :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := B₀)
      (IsScalarTower.toAlgHom A₀ A₁ A).toLinearMap (FaithfulSMul.algebraMap_injective A₁ A)
  let β : A₁ ⊗[A₀] B₀ →ₐ[A₁] B := (e.symm.toAlgHom.restrictScalars A₁).comp β₀
  refine ⟨β.range, ⟨AlgEquiv.ofInjective β (e.symm.injective.comp hβ₀)⟩, ?_⟩
  have h : Submodule.span A₁ (TensorProduct.mk A₀ A₁ B₀ 1 '' s) = ⊤ := by
    rw [← Submodule.baseChange_span, hs, Submodule.baseChange_top]
  rw [← Algebra.map_top, Subalgebra.map_toSubmodule, Algebra.top_toSubmodule, ← h,
    Submodule.map_span, Set.image_image]
  simp [β, β₀]

end Module.Flat

namespace RingHom

open CategoryTheory

/-- Flat ring maps of finite presentation spread out of small filtered colimits of commutative
rings: such a map out of the colimit is the pushout of such a map out of some stage. -/
instance preIndSpreads_flat_and_finitePresentation :
    MorphismProperty.PreIndSpreads.{u}
      (toMorphismProperty (fun f ↦ Flat f ∧ FinitePresentation f) :
        MorphismProperty CommRingCat.{u}) :=
  (Flat.isStableUnderBaseChange.and finitePresentation_isStableUnderBaseChange)
    |>.preIndSpreads_of_exists_finiteType fun {A B} _ _ _ h ↦ by
      have : Module.Flat A B := flat_algebraMap_iff.mp h.1
      have : Algebra.FinitePresentation A B := finitePresentation_algebraMap.mp h.2
      obtain ⟨A₀, B₀, _, _, e, hA₀, _, _, -⟩ :=
        Module.Flat.exists_subalgebra_fg_of_finitePresentation ℤ A B ∅
      exact ⟨A₀, B₀, inferInstance, inferInstance, inferInstance, inferInstance,
        (Subalgebra.fg_iff_finiteType A₀).mp hA₀,
        ⟨flat_algebraMap_iff.mpr inferInstance, finitePresentation_algebraMap.mpr inferInstance⟩,
        ⟨e⟩⟩

end RingHom
