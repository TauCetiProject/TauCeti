/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import Mathlib.RepresentationTheory.Rep.Basic
public import TauCeti.Algebra.Category.ModuleCat.AB

/-!
# Grothendieck AB axioms for `Rep`

For a ring `A` and a monoid `G`, the category `Rep.{w} A G` of `A`-linear representations of `G`
in universe `w` satisfies Grothendieck's axioms `AB5`, `AB4`, and `AB4*`, with no restriction on
the universe of `A` or `G`.

The forgetful functor `forget₂ (Rep.{w} A G) (ModuleCat.{w} A)` creates limits and colimits in
universe `w`, hence preserves and reflects finite limits and colimits, and preserves small limits
and colimits via `UnivLE`. Exactness of filtered colimits, coproducts, and products therefore
pulls back from `ModuleCat.{w} A` along `HasExactColimitsOfShape.domain_of_functor` and
`HasExactLimitsOfShape.domain_of_functor`.

## Main results

* `TauCeti.Rep.hasExactColimitsOfShape` and `TauCeti.Rep.hasExactLimitsOfShape`: `Rep.{w} A G`
  inherits exact colimits and limits of shape `J` from `ModuleCat.{w} A` whenever `J` has sizes
  embedded in `w`.
* `TauCeti.Rep.ab5`: `AB5OfSize.{w, w} (_root_.Rep.{w} A G)`.
* `TauCeti.Rep.ab4`: `AB4OfSize.{w} (_root_.Rep.{w} A G)`.
* `TauCeti.Rep.ab4Star`: `AB4StarOfSize.{w} (_root_.Rep.{w} A G)`.
* `TauCeti.Rep.hasExactColimitsOfShape_discrete` and
  `TauCeti.Rep.hasExactLimitsOfShape_discrete`: coproducts and products indexed by a `w`-small
  type are exact in `Rep.{w} A G`.
-/

public section

open CategoryTheory Limits

universe w w₁ w₂ u v

namespace TauCeti

namespace Rep

variable (A : Type u) [Ring A] (G : Type v) [Monoid G]

/-- Colimits of shape `J` in `Rep.{w} A G` are exact whenever `J` has sizes embedded in `w` and
colimits of shape `J` are exact in `ModuleCat.{w} A`. -/
theorem hasExactColimitsOfShape (J : Type w₁) [Category.{w₂} J] [UnivLE.{w₁, w}] [UnivLE.{w₂, w}]
    [HasColimitsOfShape J (_root_.Rep.{w} A G)] [HasColimitsOfShape J (ModuleCat.{w} A)]
    [HasExactColimitsOfShape J (ModuleCat.{w} A)] :
    HasExactColimitsOfShape J (_root_.Rep.{w} A G) := by
  have : PreservesColimitsOfSize.{w₂, w₁} (forget₂ (_root_.Rep.{w} A G) (ModuleCat.{w} A)) :=
    preservesColimitsOfSize_of_univLE.{w, w, w₂, w₁} _
  have : PreservesFiniteLimits (forget₂ (_root_.Rep.{w} A G) (ModuleCat.{w} A)) :=
    ⟨fun _ _ _ ↦ inferInstance⟩
  have : ReflectsFiniteLimits (forget₂ (_root_.Rep.{w} A G) (ModuleCat.{w} A)) :=
    { reflects := fun _ _ _ ↦ inferInstance }
  exact HasExactColimitsOfShape.domain_of_functor J (forget₂ (_root_.Rep.{w} A G) (ModuleCat.{w} A))

/-- Limits of shape `J` in `Rep.{w} A G` are exact whenever `J` has sizes embedded in `w` and
limits of shape `J` are exact in `ModuleCat.{w} A`. -/
theorem hasExactLimitsOfShape (J : Type w₁) [Category.{w₂} J] [UnivLE.{w₁, w}] [UnivLE.{w₂, w}]
    [HasLimitsOfShape J (_root_.Rep.{w} A G)] [HasLimitsOfShape J (ModuleCat.{w} A)]
    [HasExactLimitsOfShape J (ModuleCat.{w} A)] :
    HasExactLimitsOfShape J (_root_.Rep.{w} A G) := by
  have : PreservesLimitsOfSize.{w₂, w₁} (forget₂ (_root_.Rep.{w} A G) (ModuleCat.{w} A)) :=
    preservesLimitsOfSize_of_univLE.{w, w, w₂, w₁} _
  have : PreservesFiniteColimits (forget₂ (_root_.Rep.{w} A G) (ModuleCat.{w} A)) :=
    ⟨fun _ _ _ ↦ inferInstance⟩
  have : ReflectsFiniteColimits (forget₂ (_root_.Rep.{w} A G) (ModuleCat.{w} A)) :=
    { reflects := fun _ _ _ ↦ inferInstance }
  exact HasExactLimitsOfShape.domain_of_functor J (forget₂ (_root_.Rep.{w} A G) (ModuleCat.{w} A))

/-- Filtered colimits in `Rep.{w} A G` are exact (`AB5`), with no restriction on the universes of
`A` and `G`. -/
instance ab5 : AB5OfSize.{w, w} (_root_.Rep.{w} A G) where
  ofShape J _ _ := by
    have : HasColimitsOfSize.{w, w} (ModuleCat.{w} A) := inferInstance
    exact hasExactColimitsOfShape A G J

/-- Coproducts in `Rep.{w} A G` are exact (`AB4`), with no restriction on the universes of `A` and
`G`. -/
instance ab4 : AB4OfSize.{w} (_root_.Rep.{w} A G) := by
  have : HasFiniteBiproducts (_root_.Rep.{w} A G) := Abelian.hasFiniteBiproducts
  exact AB4.of_AB5 _

/-- Coproducts in `Rep.{w} A G` indexed by a `w`-small type are exact, with no restriction on the
universes of `A` and `G`. -/
instance hasExactColimitsOfShape_discrete (ι : Type w₁) [Small.{w} ι]
    [HasColimitsOfShape (Discrete ι) (_root_.Rep.{w} A G)] :
    HasExactColimitsOfShape (Discrete ι) (_root_.Rep.{w} A G) :=
  HasExactColimitsOfShape.of_domain_equivalence _ (Discrete.equivalence (equivShrink.{w} ι)).symm

/-- Products in `Rep.{w} A G` indexed by a `w`-small type are exact, with no restriction on the
universes of `A` and `G`. -/
instance hasExactLimitsOfShape_discrete (ι : Type w₁) [Small.{w} ι]
    [HasLimitsOfShape (Discrete ι) (_root_.Rep.{w} A G)] :
    HasExactLimitsOfShape (Discrete ι) (_root_.Rep.{w} A G) := by
  let e : Discrete (Shrink.{w} ι) ≌ Discrete ι := Discrete.equivalence (equivShrink.{w} ι).symm
  have : HasLimitsOfShape (Discrete (Shrink.{w} ι)) (_root_.Rep.{w} A G) := inferInstance
  have : HasExactLimitsOfShape (Discrete (Shrink.{w} ι)) (_root_.Rep.{w} A G) :=
    hasExactLimitsOfShape A G (Discrete (Shrink.{w} ι))
  exact HasExactLimitsOfShape.of_domain_equivalence _ e

/-- Products in `Rep.{w} A G` are exact (`AB4*`), with no restriction on the universes of `A` and
`G`. -/
instance ab4Star : AB4StarOfSize.{w} (_root_.Rep.{w} A G) where
  ofShape _ := inferInstance

end Rep

end TauCeti
