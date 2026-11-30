/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Rep.AB
public import TauCeti.RepresentationTheory.Smooth.Colimits

/-!
# Grothendieck AB5 and AB4 axioms for `SmoothRep`

For a ring `A` and a topological group `G` with separately continuous multiplication, the category
`SmoothRep.{w} A G` of smooth `A`-linear representations of `G` with carriers in universe `w`
satisfies Grothendieck's axioms `AB5OfSize.{w, w}` (exactness of filtered colimits with objects and
morphisms in universe `w`) and `AB4OfSize.{w}` (exactness of coproducts indexed by types in universe
`w`, and more generally by any `w`-small type), with no restriction on the universes of `A` or `G`.

The inclusion `SmoothRep.ι.{w} A G : SmoothRep.{w} A G ⥤ Rep.{w} A G` is left adjoint to the
smooth part functor (`SmoothRep.smoothPartAdjunction`), so it preserves colimits of every shape
`J` in any universe; since `SmoothRep.ι` is also fully faithful and preserves finite limits,
`HasExactColimitsOfShape.domain_of_functor` pulls exactness of colimits back from `Rep.{w} A G`
(`TauCeti.Rep.AB`), following the transfer pattern of `TauCeti/Algebra/Category/ModuleCat/AB.lean`
and Dagur Asgeirsson's Mathlib AB development.

## Main results

* `TauCeti.SmoothRep.hasExactColimitsOfShape`: `SmoothRep.{w} A G` inherits exact colimits of shape
  `J` from `Rep.{w} A G` whenever both categories have colimits of shape `J`.
* `TauCeti.SmoothRep.ab5OfSize`: `AB5OfSize.{w, w} (SmoothRep.{w} A G)`.
* `TauCeti.SmoothRep.ab4OfSize`: `AB4OfSize.{w} (SmoothRep.{w} A G)`.
* `TauCeti.SmoothRep.hasExactColimitsOfShape_discrete`: coproducts indexed by any `w`-small type
  are exact in `SmoothRep.{w} A G`.
-/

public section

open CategoryTheory Limits

universe w w₁ w₂ u v

namespace TauCeti

namespace SmoothRep

variable (A : Type u) [Ring A] (G : Type v) [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

/-- Colimits of shape `J` in `SmoothRep.{w} A G` are exact whenever colimits of shape `J` exist in
`SmoothRep.{w} A G` and `Rep.{w} A G` and are exact in `Rep.{w} A G`, with no universe restriction
on `J`. -/
theorem hasExactColimitsOfShape (J : Type w₁) [Category.{w₂} J]
    [HasColimitsOfShape J (SmoothRep.{w} A G)] [HasColimitsOfShape J (_root_.Rep.{w} A G)]
    [HasExactColimitsOfShape J (_root_.Rep.{w} A G)] :
    HasExactColimitsOfShape J (SmoothRep.{w} A G) := by
  have : PreservesColimitsOfSize.{w₂, w₁} (ι.{w} A G) :=
    (smoothPartAdjunction.{w} A G).leftAdjoint_preservesColimits.{w₂, w₁}
  have : PreservesFiniteLimits (ι.{w} A G) := ObjectProperty.preservesFiniteLimits_ι _
  exact HasExactColimitsOfShape.domain_of_functor J (ι.{w} A G)

/-- Filtered colimits in `SmoothRep.{w} A G` with objects and morphisms in universe `w` are exact
(`AB5OfSize.{w, w}`), with no restriction on the universes of `A` and `G`. -/
instance ab5OfSize : AB5OfSize.{w, w} (SmoothRep.{w} A G) where
  ofShape J _ _ := by
    have : HasExactColimitsOfShape J (_root_.Rep.{w} A G) :=
      (TauCeti.Rep.ab5.{w} A G).ofShape J
    exact hasExactColimitsOfShape A G J

/-- Coproducts in `SmoothRep.{w} A G` indexed by types in universe `w` are exact (`AB4OfSize.{w}`),
with no restriction on the universes of `A` and `G`. -/
instance ab4OfSize : AB4OfSize.{w} (SmoothRep.{w} A G) := by
  have : HasFiniteBiproducts (SmoothRep.{w} A G) := Abelian.hasFiniteBiproducts
  exact AB4.of_AB5 _

/-- Coproducts in `SmoothRep.{w} A G` indexed by any `w`-small type are exact, with no restriction
on the universes of `A` and `G`. -/
instance hasExactColimitsOfShape_discrete (ι : Type w₁) [Small.{w} ι] :
    HasExactColimitsOfShape (Discrete ι) (SmoothRep.{w} A G) :=
  HasExactColimitsOfShape.of_domain_equivalence _ (Discrete.equivalence (equivShrink.{w} ι)).symm

end SmoothRep

end TauCeti
