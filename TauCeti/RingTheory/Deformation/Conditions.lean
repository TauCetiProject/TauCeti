/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.PredeformationFunctor
public import TauCeti.RingTheory.Deformation.SmallExtension

/-!
# Schlessinger's conditions along arbitrary surjections

Schlessinger's condition (H1) asks the comparison map
`θ : F(A' ×_A A'') → F(A') ×_{F(A)} F(A'')` of a predeformation functor `F` to be surjective when
`A'' ⟶ A` is a small extension, and the Rim–Schlessinger condition (RS) asks it to be bijective
when `A'' ⟶ A` is any surjection. This file shows that in both cases it makes no difference
whether `A'' ⟶ A` ranges over small extensions or over all surjections: (H1) gives a surjective
`θ` along every surjection (Stacks, Lemma 90.10.2 (06HX)), and (RS) may be checked on small
extensions (Stacks, Lemma 90.16.3 (06J4)).

Both follow from a pasting argument. For `g₁ : A'' ⟶ B` and `g₂ : B ⟶ A`, the fibre product
`A' ×_A A''` along `g₁ ≫ g₂` is `(A' ×_A B) ×_B A''`, so surjectivity or bijectivity of `θ` for
`g₂` and for `g₁` (along every base) gives the same for `g₁ ≫ g₂`. Since every surjection of
`C_Λ` is an isomorphism or a composite of small extensions, this reduces the general case to small
extensions. Schlessinger's construction of a hull uses (H1) in this generality, along quotient
maps whose kernels are killed by the maximal ideal.

## Main results

* `TauCeti.Deformation.PredeformationFunctor.bijective_fiberProductMap_of_isIso`: `θ` is
  bijective along an isomorphism.
* `TauCeti.Deformation.PredeformationFunctor.surjective_fiberProductMap_comp` and
  `TauCeti.Deformation.PredeformationFunctor.bijective_fiberProductMap_comp`: surjectivity and
  bijectivity of `θ` along `g₁` and `g₂` give the same along `g₁ ≫ g₂`.
* `TauCeti.Deformation.PredeformationFunctor.SatisfiesH1.surjective_fiberProductMap_of_surjective`:
  under (H1), `θ` is surjective along every surjection. Stacks, Lemma 90.10.2 (06HX).
* `TauCeti.Deformation.PredeformationFunctor.isDeformationFunctor_iff_smallExtensions`: (RS) holds
  as soon as `θ` is bijective along every small extension. Stacks, Lemma 90.16.3 (06J4).

## References

* [Stacks Project, Lemma 90.10.2 (06HX)](https://stacks.math.columbia.edu/tag/06HX)
* [Stacks Project, Lemma 90.16.3 (06J4)](https://stacks.math.columbia.edu/tag/06J4)
* M. Schlessinger, *Functors of Artin rings*, Trans. Amer. Math. Soc. 130 (1968), 208–222, §2.
-/

public section

open CategoryTheory Limits

universe w u v

namespace TauCeti.Deformation.PredeformationFunctor

open ArtinLocalAlg

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  (F : PredeformationFunctor.{w} Λ k)

/-- The comparison map `θ` is bijective along an isomorphism `g : A'' ⟶ A`. -/
theorem bijective_fiberProductMap_of_isIso {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A)
    (g : A'' ⟶ A) [IsIso g] (hg : Function.Surjective g.hom.left.hom) :
    Function.Bijective (F.fiberProductMap f g hg) := by
  have := (isPullback f g hg).isIso_fst_of_isIso
  exact (F.bijective_fiberProductMap_iff f g hg).mpr
    (.of_horiz_isIso ⟨by rw [← F.obj.map_comp, ← F.obj.map_comp, pullback_condition]⟩)

section Comp

variable {A' A'' B A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g₁ : A'' ⟶ B) (g₂ : B ⟶ A)
  (hg₁ : Function.Surjective g₁.hom.left.hom) (hg₂ : Function.Surjective g₂.hom.left.hom)
  (hg : Function.Surjective (g₁ ≫ g₂).hom.left.hom)

/-- **Pasting fibre products, surjective case.** If the comparison map `θ` is surjective along
`g₂ : B ⟶ A` (for `f`) and along `g₁ : A'' ⟶ B` (for the base change `A' ×_A B ⟶ B` of `f`), then
it is surjective along `g₁ ≫ g₂`. -/
theorem surjective_fiberProductMap_comp
    (h₂ : Function.Surjective (F.fiberProductMap f g₂ hg₂))
    (h₁ : Function.Surjective (F.fiberProductMap (pullbackSnd f g₂ hg₂) g₁ hg₁)) :
    Function.Surjective (F.fiberProductMap f (g₁ ≫ g₂) hg) := by
  rintro ⟨⟨x', x''⟩, hx⟩
  rw [Functor.map_comp_apply] at hx
  -- First glue `x'` with the image of `x''` in `F(B)`, then glue the result with `x''`.
  obtain ⟨y, hy⟩ := h₂ ⟨(x', F.obj.map g₁ x''), hx⟩
  simp only [Subtype.ext_iff, Prod.ext_iff, fiberProductMap_fst, fiberProductMap_snd] at hy
  obtain ⟨z, hz⟩ := h₁ ⟨(y, x''), hy.2⟩
  simp only [Subtype.ext_iff, Prod.ext_iff, fiberProductMap_fst, fiberProductMap_snd] at hz
  -- Transport `z` along `(A' ×_A B) ×_B A'' ≅ A' ×_A A''`.
  refine ⟨F.obj.map (ArtinLocalAlg.pullbackLeftPullbackSndIso f g₁ g₂ hg₁ hg₂ hg).hom z, ?_⟩
  simp only [Subtype.ext_iff, Prod.ext_iff, fiberProductMap_fst, fiberProductMap_snd,
    ← Functor.map_comp_apply, ArtinLocalAlg.pullbackLeftPullbackSndIso_hom_fst,
    ArtinLocalAlg.pullbackLeftPullbackSndIso_hom_snd]
  rw [Functor.map_comp_apply, hz.1, hy.1]
  exact ⟨rfl, hz.2⟩

/-- **Pasting fibre products, bijective case.** If the comparison map `θ` is bijective along
`g₂ : B ⟶ A` (for `f`) and along `g₁ : A'' ⟶ B` (for the base change `A' ×_A B ⟶ B` of `f`), then
it is bijective along `g₁ ≫ g₂`. -/
theorem bijective_fiberProductMap_comp
    (h₂ : Function.Bijective (F.fiberProductMap f g₂ hg₂))
    (h₁ : Function.Bijective (F.fiberProductMap (pullbackSnd f g₂ hg₂) g₁ hg₁)) :
    Function.Bijective (F.fiberProductMap f (g₁ ≫ g₂) hg) := by
  rw [bijective_fiberProductMap_iff] at h₁ h₂ ⊢
  -- Paste the two pullback squares of types, then transport along
  -- `(A' ×_A B) ×_B A'' ≅ A' ×_A A''`.
  refine (h₁.paste_horiz h₂).of_iso
    (F.obj.mapIso (ArtinLocalAlg.pullbackLeftPullbackSndIso f g₁ g₂ hg₁ hg₂ hg))
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_ <;> simp [← Functor.map_comp]

end Comp

/-- A property `P` of the comparison maps `θ` that holds along isomorphisms and small extensions
and passes from `g₂` and `g₁` to `g₁ ≫ g₂` holds along every surjection. -/
private theorem fiberProductMap_of_surjective (P : ∀ {α β : Type w}, (α → β) → Prop)
    (hiso : ∀ ⦃A' A'' A : ArtinLocalAlg Λ k⦄ (f : A' ⟶ A) (g : A'' ⟶ A) [IsIso g]
      (hg : Function.Surjective g.hom.left.hom), P (F.fiberProductMap f g hg))
    (hsmall : ∀ ⦃A' A'' A : ArtinLocalAlg Λ k⦄ (f : A' ⟶ A) (g : A'' ⟶ A)
      (hg : IsSmallExtension g), P (F.fiberProductMap f g hg.surjective))
    (hcomp : ∀ ⦃A' A'' B A : ArtinLocalAlg Λ k⦄ (f : A' ⟶ A) (g₁ : A'' ⟶ B) (g₂ : B ⟶ A)
      (hg₁ : Function.Surjective g₁.hom.left.hom) (hg₂ : Function.Surjective g₂.hom.left.hom)
      (hg : Function.Surjective (g₁ ≫ g₂).hom.left.hom),
      P (F.fiberProductMap f g₂ hg₂) → P (F.fiberProductMap (pullbackSnd f g₂ hg₂) g₁ hg₁) →
        P (F.fiberProductMap f (g₁ ≫ g₂) hg))
    {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom) : P (F.fiberProductMap f g hg) := by
  -- The surjections `g` along which `θ` has the property `P` for every base `f`.
  let W : MorphismProperty (ArtinLocalAlg Λ k) := fun _ A g ↦
    ∃ hg : Function.Surjective g.hom.left.hom,
      ∀ ⦃A'⦄ (f : A' ⟶ A), P (F.fiberProductMap f g hg)
  have : W.IsStableUnderComposition := ⟨fun g₁ g₂ ⟨hg₁, h₁⟩ ⟨hg₂, h₂⟩ ↦
    ⟨hg₂.comp hg₁, fun _ f ↦ hcomp f g₁ g₂ hg₁ hg₂ _ (h₂ f) (h₁ _)⟩⟩
  obtain ⟨_, h⟩ := mem_of_surjective_of_smallExtension_le W
    (fun _ _ g (_ : IsIso g) ↦ ⟨(bijective_of_isIso g).surjective, fun _ f ↦ hiso f g _⟩)
    (fun _ _ g hg ↦ ⟨((smallExtension_iff g).mp hg).surjective,
      fun _ f ↦ hsmall f g ((smallExtension_iff g).mp hg)⟩) hg
  exact h f

variable {F}

/-- **(H1) along every surjection.** If `F` satisfies Schlessinger's condition (H1), the
comparison map `θ : F(A' ×_A A'') → F(A') ×_{F(A)} F(A'')` is surjective whenever `A'' ⟶ A` is
surjective, not only when it is a small extension. Stacks, Lemma 90.10.2 (06HX). -/
theorem SatisfiesH1.surjective_fiberProductMap_of_surjective [F.SatisfiesH1]
    {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom) :
    Function.Surjective (F.fiberProductMap f g hg) :=
  F.fiberProductMap_of_surjective Function.Surjective
    (fun _ _ _ f g _ hg ↦ (F.bijective_fiberProductMap_of_isIso f g hg).surjective)
    (fun _ _ _ f g hg ↦ SatisfiesH1.surjective_fiberProductMap f g hg)
    (fun _ _ _ _ f g₁ g₂ hg₁ hg₂ hg ↦ F.surjective_fiberProductMap_comp f g₁ g₂ hg₁ hg₂ hg) f g hg

/-- (H1) says exactly that the comparison map `θ` is surjective along every surjection. -/
theorem satisfiesH1_iff_surjective : F.SatisfiesH1 ↔
    ∀ ⦃A' A'' A : ArtinLocalAlg Λ k⦄ (f : A' ⟶ A) (g : A'' ⟶ A)
      (hg : Function.Surjective g.hom.left.hom), Function.Surjective (F.fiberProductMap f g hg) :=
  ⟨fun _ _ _ _ ↦ SatisfiesH1.surjective_fiberProductMap_of_surjective,
    fun h ↦ ⟨fun _ _ _ f g hg ↦ h f g hg.surjective⟩⟩

/-- **(RS) on small extensions.** A predeformation functor is a deformation functor, that is,
satisfies the Rim–Schlessinger condition, exactly when the comparison map `θ` is bijective along
every small extension. Stacks, Lemma 90.16.3 (06J4). -/
theorem isDeformationFunctor_iff_smallExtensions : F.IsDeformationFunctor ↔
    ∀ ⦃A' A'' A : ArtinLocalAlg Λ k⦄ (f : A' ⟶ A) (g : A'' ⟶ A) (hg : IsSmallExtension g),
      Function.Bijective (F.fiberProductMap f g hg.surjective) :=
  ⟨fun _ _ _ _ f g hg ↦ IsDeformationFunctor.bijective_fiberProductMap f g hg.surjective,
    fun h ↦ ⟨fun _ _ _ ↦ F.fiberProductMap_of_surjective Function.Bijective
      (fun _ _ _ f g _ hg ↦ F.bijective_fiberProductMap_of_isIso f g hg) h
      (fun _ _ _ _ f g₁ g₂ hg₁ hg₂ hg ↦ F.bijective_fiberProductMap_comp f g₁ g₂ hg₁ hg₂ hg)⟩⟩

end TauCeti.Deformation.PredeformationFunctor
