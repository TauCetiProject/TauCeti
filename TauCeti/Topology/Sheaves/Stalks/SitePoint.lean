/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.Points
public import Mathlib.Topology.Sheaves.Stalks

/-!
# The fibre functor of the site point of `x` is the stalk at `x`

A point `x` of a topological space `X` gives a point `Opens.pointGrothendieckTopology x` of the site
of open subsets of `X`. Its fibre functors on presheaves and sheaves are colimits over the open
neighbourhoods of `x`, as is the stalk. This file records the resulting natural isomorphisms, which
transport statements about points of sites to stalks.

## Main declarations

* `Opens.presheafFiberIsoStalkFunctor`: the comparison for presheaves.
* `Opens.sheafFiberIsoForgetCompStalkFunctor`: the comparison for sheaves.

Both are stated for values in a category with colimits.

## References

* P. Scholze, *Étale cohomology of diamonds*, Proposition 20.12.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

universe v u

namespace Opens

variable {X : TopCat.{u}} (x : X) {A : Type v} [Category.{u} A] [HasColimits A]

private def presheafFiberToStalk (P : X.Presheaf A) :
    (pointGrothendieckTopology x).presheafFiber.obj P ⟶ P.stalk x :=
  (pointGrothendieckTopology x).presheafFiberDesc
    (fun U h ↦ P.germ U x h.down.down) fun _ _ f _ ↦ P.germ_res f _ _

private theorem toPresheafFiber_presheafFiberToStalk (P : X.Presheaf A) (U : Opens X)
    (h : (pointGrothendieckTopology x).fiber.obj U) :
    (pointGrothendieckTopology x).toPresheafFiber U h P ≫ presheafFiberToStalk x P =
      P.germ U x h.down.down :=
  (pointGrothendieckTopology x).toPresheafFiber_presheafFiberDesc _ _ _ _

private def stalkToPresheafFiber (P : X.Presheaf A) :
    P.stalk x ⟶ (pointGrothendieckTopology x).presheafFiber.obj P :=
  colimit.desc _
    { pt := (pointGrothendieckTopology x).presheafFiber.obj P
      ι :=
        { app := fun U ↦
            (pointGrothendieckTopology x).toPresheafFiber U.unop.val ⟨⟨U.unop.property⟩⟩ P
          naturality := fun _ _ f ↦
            ((pointGrothendieckTopology x).toPresheafFiber_w
              ((OpenNhds.inclusion x).map f.unop) _ P).trans (Category.comp_id _).symm } }

private theorem germ_stalkToPresheafFiber (P : X.Presheaf A) (U : Opens X) (hx : x ∈ U) :
    P.germ U x hx ≫ stalkToPresheafFiber x P =
      (pointGrothendieckTopology x).toPresheafFiber U ⟨⟨hx⟩⟩ P := by
  unfold TopCat.Presheaf.germ stalkToPresheafFiber
  exact colimit.ι_desc _ _

private def presheafFiberObjIsoStalk (P : X.Presheaf A) :
    (pointGrothendieckTopology x).presheafFiber.obj P ≅ P.stalk x where
  hom := presheafFiberToStalk x P
  inv := stalkToPresheafFiber x P
  hom_inv_id := by
    refine (pointGrothendieckTopology x).presheafFiber_hom_ext fun U h ↦ ?_
    rw [Category.comp_id, ← Category.assoc]
    exact (congrArg (· ≫ stalkToPresheafFiber x P)
      (toPresheafFiber_presheafFiberToStalk x P U h)).trans
        (germ_stalkToPresheafFiber x P U h.down.down)
  inv_hom_id := by
    refine P.stalk_hom_ext fun U hx ↦ ?_
    rw [Category.comp_id, ← Category.assoc]
    exact (congrArg (· ≫ presheafFiberToStalk x P) (germ_stalkToPresheafFiber x P U hx)).trans
      (toPresheafFiber_presheafFiberToStalk x P U _)

/-- The fibre functor on presheaves of the site point of `x` is the stalk functor at `x`. -/
def presheafFiberIsoStalkFunctor :
    (pointGrothendieckTopology x).presheafFiber ≅ TopCat.Presheaf.stalkFunctor A x :=
  NatIso.ofComponents (presheafFiberObjIsoStalk x) fun {P Q} f ↦ by
    refine (pointGrothendieckTopology x).presheafFiber_hom_ext fun U h ↦ ?_
    exact ((pointGrothendieckTopology x).toPresheafFiber_naturality_assoc f U h _).trans <|
      (congrArg (f.app (op U) ≫ ·) (toPresheafFiber_presheafFiberToStalk x Q U h)).trans <|
      (TopCat.Presheaf.stalkFunctor_map_germ U x h.down.down f).symm.trans <|
      (congrArg (· ≫ (TopCat.Presheaf.stalkFunctor A x).map f)
        (toPresheafFiber_presheafFiberToStalk x P U h)).symm.trans (Category.assoc _ _ _)

/-- The comparison `presheafFiberIsoStalkFunctor` sends the class of a section to its germ. -/
@[reassoc (attr := simp)]
theorem toPresheafFiber_presheafFiberIsoStalkFunctor_hom_app (P : X.Presheaf A) (U : Opens X)
    (h : (pointGrothendieckTopology x).fiber.obj U) :
    (pointGrothendieckTopology x).toPresheafFiber U h P ≫
      (presheafFiberIsoStalkFunctor x).hom.app P = P.germ U x h.down.down :=
  toPresheafFiber_presheafFiberToStalk x P U h

/-- The inverse of `presheafFiberIsoStalkFunctor` sends a germ to the class of its section. -/
@[reassoc (attr := simp)]
theorem germ_presheafFiberIsoStalkFunctor_inv_app (P : X.Presheaf A) (U : Opens X) (hx : x ∈ U) :
    P.germ U x hx ≫ (presheafFiberIsoStalkFunctor x).inv.app P =
      (pointGrothendieckTopology x).toPresheafFiber U ⟨⟨hx⟩⟩ P :=
  germ_stalkToPresheafFiber x P U hx

/-- The sheaf fibre functor of the site point of `x` is the stalk of the underlying presheaf. -/
def sheafFiberIsoForgetCompStalkFunctor :
    (pointGrothendieckTopology x).sheafFiber ≅
      TopCat.Sheaf.forget A X ⋙ TopCat.Presheaf.stalkFunctor A x :=
  Functor.isoWhiskerLeft (TopCat.Sheaf.forget A X) (presheafFiberIsoStalkFunctor x)

/-- The components of `sheafFiberIsoForgetCompStalkFunctor` are those of
`presheafFiberIsoStalkFunctor` at the underlying presheaf. -/
@[simp]
theorem sheafFiberIsoForgetCompStalkFunctor_hom_app (F : TopCat.Sheaf A X) :
    (sheafFiberIsoForgetCompStalkFunctor x).hom.app F =
      (presheafFiberIsoStalkFunctor x).hom.app F.obj :=
  (rfl)

/-- The components of the inverse of `sheafFiberIsoForgetCompStalkFunctor` are those of the
inverse of `presheafFiberIsoStalkFunctor` at the underlying presheaf. -/
@[simp]
theorem sheafFiberIsoForgetCompStalkFunctor_inv_app (F : TopCat.Sheaf A X) :
    (sheafFiberIsoForgetCompStalkFunctor x).inv.app F =
      (presheafFiberIsoStalkFunctor x).inv.app F.obj :=
  (rfl)

end Opens
