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
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

universe v u

namespace Opens

variable {X : TopCat.{u}} (x : X) {A : Type v} [Category.{u} A] [HasColimits A]

/-- The open neighbourhoods of `x`, as elements of the fibre functor of the site point of `x`. -/
private def openNhdsToElements :
    OpenNhds x ⥤ (pointGrothendieckTopology x).fiber.Elements where
  obj U := Functor.elementsMk _ U.val ⟨⟨U.property⟩⟩
  map f := Functor.Elements.homMk ((OpenNhds.inclusion x).map f) (Subsingleton.elim _ _)

/-- Each element of the fibre functor is the image of the open neighbourhood that carries it. -/
private instance : (openNhdsToElements x).Initial :=
  Functor.initial_of_exists_of_isCofiltered _
    (fun d ↦ ⟨⟨d.obj, d.val.down.down⟩, ⟨𝟙 _⟩⟩)
    (fun _ _ ↦ ⟨_, 𝟙 _, by ext; exact Subsingleton.elim _ _⟩)

/-- The fibre functor on presheaves of the site point of `x` is the stalk functor at `x`. -/
def presheafFiberIsoStalkFunctor :
    (pointGrothendieckTopology x).presheafFiber ≅ TopCat.Presheaf.stalkFunctor A x :=
  Functor.isoWhiskerLeft
    ((Functor.whiskeringLeft _ _ A).obj
      (Functor.Elements.π (pointGrothendieckTopology x).fiber).op)
    (Functor.Final.colimIso (openNhdsToElements x).op).symm

/-- The comparison `presheafFiberIsoStalkFunctor` sends the class of a section to its germ. -/
@[reassoc (attr := simp)]
theorem toPresheafFiber_presheafFiberIsoStalkFunctor_hom_app (P : X.Presheaf A) (U : Opens X)
    (h : (pointGrothendieckTopology x).fiber.obj U) :
    (pointGrothendieckTopology x).toPresheafFiber U h P ≫
      (presheafFiberIsoStalkFunctor x).hom.app P = P.germ U x h.down.down :=
  Functor.Final.ι_colimitIso_inv (openNhdsToElements x).op
    ((Functor.Elements.π (pointGrothendieckTopology x).fiber).op ⋙ P)
    (op ⟨U, h.down.down⟩)

/-- The inverse of `presheafFiberIsoStalkFunctor` sends a germ to the class of its section. -/
@[reassoc (attr := simp)]
theorem germ_presheafFiberIsoStalkFunctor_inv_app (P : X.Presheaf A) (U : Opens X) (hx : x ∈ U) :
    P.germ U x hx ≫ (presheafFiberIsoStalkFunctor x).inv.app P =
      (pointGrothendieckTopology x).toPresheafFiber U ⟨⟨hx⟩⟩ P :=
  Functor.Final.ι_colimitIso_hom (openNhdsToElements x).op
    ((Functor.Elements.π (pointGrothendieckTopology x).fiber).op ⋙ P) (op ⟨U, hx⟩)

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
