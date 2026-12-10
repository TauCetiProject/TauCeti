/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Category.Coproducts
public import TauCeti.RepresentationTheory.Crystal.Component

/-!
# A normal crystal is the coproduct of its connected components

The inclusions `TauCeti.NormalCrystal.componentHom` of the connected components of a normal
crystal form a coproduct cofan in `TauCeti.NormalCrystalCat P b`. Its comparison with the direct
sum of the components (`TauCeti.NormalCrystalCat.isColimitSigmaCofan`) is the strict isomorphism
`TauCeti.NormalCrystal.sigmaComponentsIso`.

## Main definitions

* `TauCeti.NormalCrystalCat.componentCofan`: a normal crystal with the inclusions of its
  connected components.

## Main results

* `TauCeti.NormalCrystalCat.isColimitComponentCofan`: a normal crystal is the coproduct of its
  connected components.
* `TauCeti.NormalCrystalCat.hom_isColimitComponentCofan_desc_apply`: the induced morphism out of
  the crystal applies, on each element, the given morphism out of its component.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §7.
-/

public section

open CategoryTheory Limits

universe x u v w

namespace TauCeti.NormalCrystalCat

variable {ι : Type u} {X : Type v} {Y : Type w} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {b : P.Base} (c : NormalCrystalCat.{x} P b)

open NormalCrystal

/-- A normal crystal with the inclusions of its connected components. -/
abbrev componentCofan :
    Cofan fun C : c.crystal.graph.ConnectedComponent ↦ of (c.crystal.component C) :=
  Cofan.mk c fun C ↦ ofHom (c.crystal.componentHom C)

/-- **A normal crystal is the coproduct of its connected components**: it is the direct sum of
its components through `TauCeti.NormalCrystal.sigmaComponentsIso`. -/
def isColimitComponentCofan : IsColimit (componentCofan c) :=
  (isColimitSigmaCofan _).ofIsoColimit
    (Cofan.ext c.crystal.sigmaComponentsIso.toIso fun C ↦ by ext; simp)

/-- The morphism out of a crystal induced by morphisms out of its components applies, on each
element, the morphism out of its component. The source is pinned to `c` (rather than the
cofan point) so that the left-hand side is in simp normal form. -/
@[simp]
theorem hom_isColimitComponentCofan_desc_apply (s : Cofan fun C ↦ of (c.crystal.component C))
    (y : c) :
    Hom.hom (c := c) ((isColimitComponentCofan c).desc s) y =
      (s.inj (c.crystal.graph.connectedComponentMk y)).hom ⟨y, rfl⟩ := by
  simp [isColimitComponentCofan]

end TauCeti.NormalCrystalCat
