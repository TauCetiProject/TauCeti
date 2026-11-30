/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Basic
public import TauCeti.Algebra.Category.ModuleCat.AB

/-!
# Grothendieck AB5 and AB4 axioms for `Rep`

For a ring `A` and a monoid `G`, the category `Rep.{w} A G` of `A`-linear representations of `G`
with carriers in universe `w` satisfies Grothendieck's axioms `AB5OfSize.{w, w}` (exactness of
filtered colimits with objects and morphisms in universe `w`) and `AB4OfSize.{w}` (exactness of
coproducts indexed by types in universe `w`, and more generally by any `w`-small type), with no
restriction on the universes of `A` or `G`.

The forgetful functor `forget₂ (Rep.{w} A G) (ModuleCat.{w} A)` preserves and reflects finite limits
and is naturally isomorphic to `Action.forget (ModuleCat.{w} A) G` (after passing through
`Rep.RepToAction`), so it preserves colimits of every shape `J` for which `Rep.{w} A G` and
`ModuleCat.{w} A` have colimits of shape `J`, with no universe embedding hypothesis on `J`.
Exactness of colimits therefore pulls back from `ModuleCat.{w} A` along
`HasExactColimitsOfShape.domain_of_functor`, following the transfer pattern of
`TauCeti/Algebra/Category/ModuleCat/AB.lean` and Dagur Asgeirsson's Mathlib AB development for
`ModuleCat`.

## Main results

* `TauCeti.Rep.hasExactColimitsOfShape`: `Rep.{w} A G` inherits exact colimits of shape `J` from
  `ModuleCat.{w} A` whenever both categories have colimits of shape `J`.
* `TauCeti.Rep.ab5`: `AB5OfSize.{w, w} (_root_.Rep.{w} A G)`.
* `TauCeti.Rep.ab4`: `AB4OfSize.{w} (_root_.Rep.{w} A G)`.
* `TauCeti.Rep.hasExactColimitsOfShape_discrete`: coproducts indexed by any `w`-small type are exact
  in `Rep.{w} A G`.
-/

public section

open CategoryTheory Limits

universe w w₁ w₂ u v

namespace TauCeti

namespace Rep

variable (A : Type u) [Ring A] (G : Type v) [Monoid G]

/-- Colimits of shape `J` in `Rep.{w} A G` are exact whenever colimits of shape `J` exist in
`Rep.{w} A G` and are exact in `ModuleCat.{w} A`. -/
theorem hasExactColimitsOfShape (J : Type w₁) [Category.{w₂} J]
    [HasColimitsOfShape J (_root_.Rep.{w} A G)] [HasColimitsOfShape J (ModuleCat.{w} A)]
    [HasExactColimitsOfShape J (ModuleCat.{w} A)] :
    HasExactColimitsOfShape J (_root_.Rep.{w} A G) := by
  have : PreservesColimitsOfShape J (forget₂ (_root_.Rep.{w} A G) (ModuleCat.{w} A)) :=
    preservesColimitsOfShape_of_natIso (_root_.Rep.forgetNatIsoActionForget A G).symm
  have : PreservesFiniteLimits (forget₂ (_root_.Rep.{w} A G) (ModuleCat.{w} A)) :=
    ⟨fun _ _ _ ↦ inferInstance⟩
  have : ReflectsFiniteLimits (forget₂ (_root_.Rep.{w} A G) (ModuleCat.{w} A)) :=
    { reflects := fun _ _ _ ↦ inferInstance }
  exact HasExactColimitsOfShape.domain_of_functor J (forget₂ (_root_.Rep.{w} A G) (ModuleCat.{w} A))

/-- Filtered colimits in `Rep.{w} A G` with objects and morphisms in universe `w` are exact
(`AB5OfSize.{w, w}`), with no restriction on the universes of `A` and `G`. -/
instance ab5 : AB5OfSize.{w, w} (_root_.Rep.{w} A G) where
  ofShape J _ _ := by
    have : HasColimitsOfSize.{w, w} (ModuleCat.{w} A) := inferInstance
    exact hasExactColimitsOfShape A G J

/-- Coproducts in `Rep.{w} A G` indexed by types in universe `w` are exact (`AB4OfSize.{w}`),
with no restriction on the universes of `A` and `G`. -/
instance ab4 : AB4OfSize.{w} (_root_.Rep.{w} A G) := by
  have : HasFiniteBiproducts (_root_.Rep.{w} A G) := Abelian.hasFiniteBiproducts
  exact AB4.of_AB5 _

/-- Coproducts in `Rep.{w} A G` indexed by any `w`-small type are exact, with no restriction on
the universes of `A` and `G`. -/
instance hasExactColimitsOfShape_discrete (ι : Type w₁) [Small.{w} ι]
    [HasColimitsOfShape (Discrete ι) (_root_.Rep.{w} A G)] :
    HasExactColimitsOfShape (Discrete ι) (_root_.Rep.{w} A G) :=
  HasExactColimitsOfShape.of_domain_equivalence _ (Discrete.equivalence (equivShrink.{w} ι)).symm

end Rep

end TauCeti
