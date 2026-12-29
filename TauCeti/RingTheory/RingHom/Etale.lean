/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Ind
public import Mathlib.RingTheory.RingHom.Etale
import TauCeti.RingTheory.RingHom.PreIndSpreads
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.RingTheory.Smooth.NoetherianDescent
import TauCeti.CategoryTheory.MorphismProperty.Ind

/-!
# Étale ring maps out of filtered colimits

Let `A = colim Aᵢ` be a small filtered colimit of commutative rings and `A → B` an étale ring map.
This file shows that `A → B` is the pushout of an étale ring map `Aⱼ → Bⱼ` out of some stage, i.e.
`B ≅ A ⊗[Aⱼ] Bⱼ`. In the language of Mathlib's `MorphismProperty.PreIndSpreads`, étale ring maps
spread out of filtered colimits.

No finiteness or noetherian hypothesis is imposed on the stages.

Together with the stability of étale ring maps under composition and cobase change and their
finite presentability, this makes filtered colimits of étale ring maps stable under composition
(`CategoryTheory.MorphismProperty.isStableUnderComposition_ind`).

Composition preserves étaleness also when the three rings live in different universes
(`RingHom.Etale.comp`). This is the ring-homomorphism form of `Algebra.Etale.comp`. If
`g ∘ f` is étale and `f` is unramified, then `g` is étale (`RingHom.Etale.of_comp`).

## Main results

* `RingHom.Etale.preIndSpreads`: étale ring maps out of a small filtered colimit of commutative
  rings are pushouts of étale ring maps out of a stage.
* `RingHom.Etale.isStableUnderComposition_ind`: filtered colimits of étale ring maps, in the
  sense of `CategoryTheory.MorphismProperty.ind`, are stable under composition.
* `RingHom.Etale.comp`: the composite of two étale ring homomorphisms, in arbitrary universes, is
  étale.
* `RingHom.Etale.of_comp`: if `g ∘ f` is étale and `f` is unramified, then `g` is étale.
* `RingHom.Etale.formallyEtale`: étale ring homomorphisms are formally étale.
* `RingHom.FormallyEtale.formallyUnramified`: formally étale ring homomorphisms are formally
  unramified.

## References

* [Stacks Project, Lemma 10.143.3 (8) (00U2)](https://stacks.math.columbia.edu/tag/00U2), for
  the noetherian models of étale algebras.
* [Stacks Project, Tag 0BSI](https://stacks.math.columbia.edu/tag/0BSI), for the
  composition of ind-étale ring maps.
-/

public section

universe u

open CategoryTheory Limits
open scoped TensorProduct

namespace RingHom

/-- Étale ring maps, as morphisms of commutative rings, are stable under composition. -/
instance Etale.isStableUnderComposition_toMorphismProperty :
    (toMorphismProperty Etale).IsStableUnderComposition where
  comp_mem f g hf hg := Etale.stableUnderComposition f.hom g.hom hf hg

/-- Étale ring maps, as morphisms of commutative rings, are stable under cobase change. -/
instance Etale.isStableUnderCobaseChange_toMorphismProperty :
    (toMorphismProperty Etale).IsStableUnderCobaseChange :=
  isStableUnderCobaseChange_toMorphismProperty_iff.mpr Etale.isStableUnderBaseChange

/-- Étale ring maps are finitely presentable as objects of the under category of their source. -/
theorem Etale.toMorphismProperty_le_isFinitelyPresentable :
    toMorphismProperty Etale ≤ MorphismProperty.isFinitelyPresentable.{u} CommRingCat.{u} :=
  fun _ _ f hf ↦
    let := f.hom.toAlgebra
    have : Algebra.Etale _ _ := hf
    CommRingCat.isFinitelyPresentable_hom f (inferInstanceAs (Algebra.FinitePresentation _ _))

-- By `Algebra.Etale.exists_subalgebra_fg`, an étale algebra is the base change of an étale algebra
-- over a subring of finite type over `ℤ`, so the criterion
-- `RingHom.IsStableUnderBaseChange.preIndSpreads_of_exists_finiteType` applies.
/-- Étale ring maps spread out of small filtered colimits of commutative rings: an étale ring map
out of the colimit is the pushout of an étale ring map out of some stage. -/
instance Etale.preIndSpreads :
    MorphismProperty.PreIndSpreads.{u}
      (toMorphismProperty Etale : MorphismProperty CommRingCat.{u}) :=
  Etale.isStableUnderBaseChange.preIndSpreads_of_exists_finiteType fun {A B} _ _ _ h ↦ by
    have : Algebra.Etale A B := etale_algebraMap.mp h
    obtain ⟨A₀, B₀, _, _, hA₀, _, e⟩ := Algebra.Etale.exists_subalgebra_fg ℤ A B
    exact ⟨A₀, B₀, inferInstance, inferInstance, inferInstance, inferInstance,
      (Subalgebra.fg_iff_finiteType A₀).mp hA₀, etale_algebraMap.mpr inferInstance, e⟩

/-- Filtered colimits of étale ring maps are stable under composition (Stacks, Tag 0BSI). -/
instance Etale.isStableUnderComposition_ind :
    (MorphismProperty.ind.{u}
      (toMorphismProperty Etale : MorphismProperty CommRingCat.{u})).IsStableUnderComposition :=
  MorphismProperty.isStableUnderComposition_ind Etale.toMorphismProperty_le_isFinitelyPresentable

section Comp

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- The composite of two étale ring homomorphisms is étale. -/
theorem Etale.comp {f : R →+* S} {g : S →+* T} (hg : g.Etale) (hf : f.Etale) :
    (g.comp f).Etale := by
  algebraize [f, g, g.comp f]
  exact Algebra.Etale.comp R S T

/-- If `g ∘ f` is étale and `f` is unramified, that is, formally unramified and of finite type, then
`g` is étale. In particular, an `R`-algebra homomorphism between étale `R`-algebras is étale. -/
theorem Etale.of_comp {f : R →+* S} {g : S →+* T} (hf : f.FormallyUnramified)
    (hf' : f.FiniteType) (hgf : (g.comp f).Etale) : g.Etale := by
  algebraize [f, g, g.comp f]
  exact { formallyEtale := .of_restrictScalars (R := R)
          finitePresentation := .of_restrict_scalars_finitePresentation R S T }

end Comp

/-- An étale ring homomorphism is formally étale. -/
theorem Etale.formallyEtale {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : f.Etale) : f.FormallyEtale := by
  algebraize [f]
  exact Algebra.Etale.formallyEtale

/-- A formally étale ring homomorphism is formally unramified. -/
theorem FormallyEtale.formallyUnramified {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : f.FormallyEtale) : f.FormallyUnramified := by
  algebraize [f]
  exact formallyUnramified_algebraMap.2 inferInstance

end RingHom
