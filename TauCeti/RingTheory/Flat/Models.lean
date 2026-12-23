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
`R`-subalgebra `A₀` of `A` (`Module.Flat.exists_subalgebra_fg_of_finitePresentation`). The
finitely presented algebra `B` first descends to some `B₁` over a finitely generated, hence
Noetherian, subring `A₁ ⊆ A`
(`Algebra.FinitePresentation.exists_subalgebra_fg_isPushout_and_subset_range`). Flatness of
`A ⊗[A₁] B₁` over `A` then descends to `A₂ ⊗[A₁] B₁` over a finitely generated `A₁`-subalgebra
`A₂ ⊆ A` (`Module.Flat.exists_fg_forall_flat_baseChange`), and `A₂` is a finitely generated
ring. Base change along `A₂ ⊆ R[A₂]` gives the model over an `R`-subalgebra. The statement is
the analogue for flat algebras of finite presentation of Mathlib's
`Algebra.Smooth.exists_subalgebra_fg` (Judith Ludwig and Christian Merten).

For `R = ℤ` this is the input that
`RingHom.IsStableUnderBaseChange.preIndSpreads_of_exists_finiteType` needs: flat
ring maps of finite presentation out of a small filtered colimit of commutative rings are pushouts
of such maps out of some stage (`RingHom.preIndSpreads_flat_and_finitePresentation`). This is the
ring-level step of the inheritance of flatness by a finite stage of a cofiltered limit of schemes
(Stacks, Lemma 32.8.7 (04AI)).

## Main results

* `Module.Flat.exists_subalgebra_fg_of_finitePresentation`: models of flat finitely presented
  algebras over finitely generated subalgebras.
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
    [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B] [Algebra.FinitePresentation A B] :
    ∃ (A₀ : Subalgebra ℤ A) (B₀ : Type u) (_ : CommRing B₀) (_ : Algebra A₀ B₀),
      A₀.FG ∧ Module.Flat A₀ B₀ ∧ Algebra.FinitePresentation A₀ B₀ ∧
        Nonempty (B ≃ₐ[A] A ⊗[A₀] B₀) := by
  -- A finitely presented model `B₁` over a Noetherian subring `A₁`.
  obtain ⟨A₁, B₁, _, _, _, _, hA₁, _, _, -⟩ :=
    Algebra.FinitePresentation.exists_subalgebra_fg_isPushout_and_subset_range ℤ A B ∅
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
  -- The subring `A₂.restrictScalars ℤ` has the same elements as `A₂`.
  exact ⟨A₂.restrictScalars ℤ, A₂ ⊗[A₁] B₁, inferInstance, inferInstanceAs (Algebra A₂ _),
    (Subalgebra.fg_iff_finiteType _).mpr this, hflat₂,
    inferInstanceAs (Algebra.FinitePresentation A₂ _),
    ⟨e.symm.trans (Algebra.TensorProduct.cancelBaseChange A₁ A₂ A A B₁).symm⟩⟩

/-- Let `A` be an `R`-algebra. A flat `A`-algebra `B` of finite presentation is, up to
`A`-isomorphism, the base change `A ⊗[A₀] B₀` of a flat `A₀`-algebra `B₀` of finite presentation
over a finitely generated `R`-subalgebra `A₀` of `A`. -/
theorem exists_subalgebra_fg_of_finitePresentation (R : Type*) [CommRing R] (A : Type u)
    (B : Type*) [CommRing A] [CommRing B] [Algebra R A] [Algebra A B] [Module.Flat A B]
    [Algebra.FinitePresentation A B] :
    ∃ (A₀ : Subalgebra R A) (B₀ : Type u) (_ : CommRing B₀) (_ : Algebra A₀ B₀),
      A₀.FG ∧ Module.Flat A₀ B₀ ∧ Algebra.FinitePresentation A₀ B₀ ∧
        Nonempty (B ≃ₐ[A] A ⊗[A₀] B₀) := by
  obtain ⟨A₁, B₁, _, _, ⟨s, hs⟩, _, _, ⟨e⟩⟩ := exists_subalgebra_fg_of_finitePresentation_int A B
  -- Extend the scalars of the model from `A₁ = ℤ[s]` to `A₀ = R[s]`.
  let A₀ : Subalgebra R A := Algebra.adjoin R s
  have hle : A₁ ≤ A₀.restrictScalars ℤ :=
    hs ▸ Algebra.adjoin_le (Algebra.subset_adjoin (R := R))
  let : Algebra A₁ A₀ := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower A₁ A₀ A := .of_algebraMap_eq fun _ ↦ rfl
  exact ⟨A₀, A₀ ⊗[A₁] B₁, inferInstance, inferInstance, ⟨s, rfl⟩, inferInstance, inferInstance,
    ⟨e.trans (Algebra.TensorProduct.cancelBaseChange A₁ A₀ A A B₁).symm⟩⟩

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
      obtain ⟨A₀, B₀, _, _, hA₀, _, _, e⟩ :=
        Module.Flat.exists_subalgebra_fg_of_finitePresentation ℤ A B
      exact ⟨A₀, B₀, inferInstance, inferInstance, inferInstance, inferInstance,
        (Subalgebra.fg_iff_finiteType A₀).mp hA₀,
        ⟨flat_algebraMap_iff.mpr inferInstance, finitePresentation_algebraMap.mpr inferInstance⟩,
        e⟩

end RingHom
