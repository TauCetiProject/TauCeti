/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import TauCeti.RepresentationTheory.Crystal.Category.Basic
public import TauCeti.RepresentationTheory.Crystal.Sigma

/-!
# Coproducts of normal crystals

The direct sum of a family of normal crystals (`TauCeti.NormalCrystal.sigma`), with the inclusions
of the summands, is a coproduct in `TauCeti.NormalCrystalCat P b`. The morphism out of it induced
by a family of morphisms out of the summands is `TauCeti.NormalCrystal.StrictHom.sigmaElim`.

## Main definitions

* `TauCeti.NormalCrystalCat.sigmaCofan`: the direct sum as a cofan.

## Main results

* `TauCeti.NormalCrystalCat.isColimitSigmaCofan`: the direct sum is a coproduct.
* `TauCeti.NormalCrystalCat.hasCoproducts`: `TauCeti.NormalCrystalCat` has all small
  coproducts.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §7.
-/

public section

open CategoryTheory Limits

universe x u v w

namespace TauCeti.NormalCrystalCat

variable {ι : Type u} {X : Type v} {Y : Type w} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {b : P.Base} {κ : Type x} (F : κ → NormalCrystalCat.{x} P b)

open NormalCrystal

/-- The direct sum of a family of normal crystals, with the inclusions of the summands. -/
abbrev sigmaCofan : Cofan F :=
  Cofan.mk (of (sigma fun k ↦ (F k).crystal)) fun k ↦
    ofHom (StrictHom.sigmaMk (fun k ↦ (F k).crystal) k)

/-- The morphism out of the direct sum induced by a cofan; its underlying strict morphism is
`TauCeti.NormalCrystal.StrictHom.sigmaElim`. -/
abbrev sigmaDesc (s : Cofan F) : (sigmaCofan F).pt ⟶ s.pt :=
  ofHom (d := s.pt) (StrictHom.sigmaElim (c := fun k ↦ (F k).crystal) fun k ↦ (s.inj k).hom)

/-- **The direct sum is the coproduct**: strict morphisms out of the direct sum correspond to
families of strict morphisms out of the summands. -/
def isColimitSigmaCofan : IsColimit (sigmaCofan F) :=
  Cofan.IsColimit.mk _ (sigmaDesc F)
    (fun s k ↦ hom_ext (StrictHom.sigmaElim_comp_sigmaMk _ k))
    (fun s m hm ↦ hom_ext (StrictHom.sigma_ext fun k ↦ by
      simpa using congrArg Hom.hom (hm k)))

@[simp]
theorem isColimitSigmaCofan_desc (s : Cofan F) :
    (isColimitSigmaCofan F).desc s = sigmaDesc F s := (rfl)

instance hasCoproducts : HasCoproducts.{x} (NormalCrystalCat.{x} P b) :=
  hasCoproducts_of_colimit_cofans sigmaCofan isColimitSigmaCofan

end TauCeti.NormalCrystalCat
