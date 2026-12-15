/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Ext.WithAction
public import TauCeti.Algebra.Homology.Ext.Product
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module

/-!
# Derived completeness of `Ext` groups

Let `F` be an object of an abelian category `C` with an action `ρ : R →+* End F` of a commutative
ring `R`, so that every `Extⁿ(P, F)` is an `R`-module (`TauCeti.Abelian.ExtWithAction`).

The telescope map `(xⱼ) ↦ (xⱼ - f • xⱼ₊₁)` defining derived completeness
(`TauCeti.IsDerivedComplete`) has a counterpart on a product `∏_ℕ F` of copies of `F`: the
endomorphism with components `πⱼ - πⱼ₊₁ ≫ ρ(f)`. When `C` has enough injectives and countable
products in `C` are exact, `Extⁿ(P, -)` turns the product into the product of copies of
`Extⁿ(P, F)` (`CategoryTheory.Abelian.Ext.addEquivProduct`), and this endomorphism into the
telescope map of `Extⁿ(P, F)`. So if it is an isomorphism for every `f ∈ I`, every `Extⁿ(P, F)`
is derived `I`-complete (`TauCeti.Abelian.ExtWithAction.isDerivedComplete_of_isIso`).

This is the product argument for the derived completeness of cohomology. For functor cohomology,
`CategoryTheory.Functor.isDerivedComplete_extWithAction` proves derived completeness by dimension
shifting along projective presentations instead, under hypotheses on the size of the source
category. The argument here replaces these hypotheses by three others: `C` has enough injectives,
countable products in `C` are exact, and for every `f ∈ I` the telescope endomorphism of `∏_ℕ F`
is an isomorphism. Products in functor categories to abelian groups are exact. Such a functor
category has enough injectives when the source category is small, since it is then a Grothendieck
abelian category, but this size argument does not apply to large source categories such as
`TauCeti.TestRingCat`. The telescope isomorphism must also be established for the coefficient
functor, so this file does not reprove that result.

## Main results

* `TauCeti.Abelian.ExtWithAction.isDerivedComplete_of_isIso`: if the telescope endomorphisms of
  `∏_ℕ F` are isomorphisms for all `f ∈ I`, every `Extⁿ(P, F)` is derived `I`-complete.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/PadicComparison/Completion.lean` (declaration
  `New.Variety.IsDerivedComplete.cohomology`); Apache 2.0, Copyright 2026 Anthropic, PBC. The
  statement is adapted from this declaration and stated for an object with an action in an abelian
  category with exact countable products; the proof follows its plan, through the commutation of
  `Ext` with the product of countably many copies of `F`.
* [Stacks Project, Tag 091N](https://stacks.math.columbia.edu/tag/091N), for derived
  completeness.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Abelian.Ext CategoryTheory.Limits

universe w v u

namespace TauCeti.Abelian.ExtWithAction

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {R : Type*} [CommRing R] {F : C}
  (ρ : R →+* End F)

/-- **Derived completeness of `Ext`.** Let `c` exhibit `c.pt` as the product `∏_ℕ F` of countably
many copies of an object `F` with an action `ρ` of `R`, in an abelian category with enough
injectives and exact countable products. If for every `f ∈ I` the endomorphism of `c.pt` with
components `πⱼ - πⱼ₊₁ ≫ ρ(f)` is an isomorphism, then every `Extⁿ(P, F)` is derived
`I`-complete. -/
theorem isDerivedComplete_of_isIso [HasLimitsOfShape (Discrete ℕ) C]
    [HasExactLimitsOfShape (Discrete ℕ) C] [EnoughInjectives C] {I : Ideal R}
    {c : Fan fun _ : ℕ ↦ F} (hc : IsLimit c)
    (h : ∀ f ∈ I, IsIso (Fan.IsLimit.lift hc fun j ↦ c.proj j - c.proj (j + 1) ≫ (ρ f).asHom))
    (P : C) (n : ℕ) : IsDerivedComplete I (ExtWithAction ρ P n) := by
  refine isDerivedComplete_iff.2 fun f hf ↦ ?_
  set T := Fan.IsLimit.lift hc fun j ↦ c.proj j - c.proj (j + 1) ≫ (ρ f).asHom
  have hT (j : ℕ) : T ≫ c.proj j = c.proj j - c.proj (j + 1) ≫ (ρ f).asHom :=
    Fan.IsLimit.fac hc _ j
  have := h f hf
  -- `Extⁿ(P, ∏_ℕ F)` is the product of copies of `Extⁿ(P, F)`.
  let e : Ext.{w} P c.pt n ≃+ (ℕ → ExtWithAction ρ P n) :=
    (addEquivProduct P hc n).trans (AddEquiv.piCongrRight fun _ ↦ (toExt ρ).symm)
  have he (x : Ext.{w} P c.pt n) (j : ℕ) :
      toExt ρ (e x j) = x.comp (mk₀ (c.proj j)) (add_zero n) := by
    simp [e]
  -- Under `e`, composition with the isomorphism `T` is the telescope map of `Extⁿ(P, F)`.
  have hsq : ⇑(telescope (ExtWithAction ρ P n) f) ∘ e =
      e ∘ TauCeti.extAddEquivOfIso (Iso.refl P) (asIso T) n := by
    ext x j
    apply (toExt ρ).injective
    -- Both coordinates are `x ∘ πⱼ - x ∘ (πⱼ₊₁ ≫ ρ(f))`: on the right, `T ≫ πⱼ = πⱼ - πⱼ₊₁ ≫ ρ(f)`.
    simp [he, hT, telescope_apply, mk₀_comp_mk₀]
  exact (Function.Bijective.of_comp_iff _ e.bijective).1
    (hsq ▸ e.bijective.comp (AddEquiv.bijective _))

end TauCeti.Abelian.ExtWithAction
