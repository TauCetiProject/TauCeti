/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import TauCeti.Topology.Sheaves.Stalks

/-!
# Stalks of constant sheaves

The stalk at a point `x` of the constant presheaf with value `M` on a topological space is `M`
(`TopCat.Presheaf.stalkConstIso`): it is the colimit of a constant diagram over the open
neighbourhoods of `x`, a cofiltered hence connected category. Since sheafification does not change
stalks, the stalk at `x` of the constant sheaf with value `M` is also `M`
(`TopCat.Sheaf.stalkConstantSheafIso`). Thus a constant sheaf determines its value, which is how
finiteness conditions on the value of a constant sheaf are read off from its stalks, and why on a
nonempty space isomorphic constant sheaves have isomorphic values
(`TopCat.Sheaf.nonempty_iso_of_constantSheaf_iso`).
-/

public section

open CategoryTheory Limits TopologicalSpace

universe u

noncomputable section

namespace TopCat.Presheaf

variable {C : Type*} [Category.{u} C] [HasColimits C] {X : TopCat.{u}}

/-- The stalk at any point of the constant presheaf with value `M` is `M`, since the category of
open neighbourhoods of a point is connected. -/
def stalkConstIso (M : C) (x : X) :
    stalk ((Functor.const (Opens X)ᵒᵖ).obj M : X.Presheaf C) x ≅ M :=
  haveI : IsConnected (OpenNhds x)ᵒᵖ := IsFiltered.isConnected _
  colimit.isoColimitCocone ⟨constCocone _ M, isColimitConstCocone _ M⟩

/-- Under `TopCat.Presheaf.stalkConstIso`, every germ of a constant presheaf is the identity of its
value. -/
@[reassoc (attr := simp)]
theorem germ_stalkConstIso_hom (M : C) (U : Opens X) (x : X) (hx : x ∈ U) :
    germ ((Functor.const (Opens X)ᵒᵖ).obj M : X.Presheaf C) U x hx ≫ (stalkConstIso M x).hom =
      𝟙 M :=
  colimit.isoColimitCocone_ι_hom _ _

end TopCat.Presheaf

namespace TopCat.Sheaf

open TopCat.Presheaf

variable {C : Type*} [Category.{u} C] [HasColimits C] {X : TopCat.{u}}
  [HasWeakSheafify (Opens.grothendieckTopology X) C]

/-- The stalk at any point of the constant sheaf with value `M` is `M`: sheafification does not
change stalks, and the stalks of the constant presheaf are `M`. -/
def stalkConstantSheafIso (M : C) (x : X) :
    stalk ((constantSheaf (Opens.grothendieckTopology X) C).obj M).obj x ≅ M :=
  -- The instance is passed explicitly: `isIso_stalkFunctor_map_toSheafify` is stated for a map in
  -- `X.Presheaf C`, and instance search does not find it for the same map elaborated here.
  (@asIso _ _ _ _ _ (isIso_stalkFunctor_map_toSheafify x
    ((Functor.const (Opens X)ᵒᵖ).obj M))).symm ≪≫ stalkConstIso M x

/-- The inverse of `TopCat.Sheaf.stalkConstantSheafIso` is the inverse of
`TopCat.Presheaf.stalkConstIso` followed by the stalk map of the sheafification unit. -/
theorem stalkConstantSheafIso_inv (M : C) (x : X) :
    (stalkConstantSheafIso M x).inv = (stalkConstIso M x).inv ≫ (stalkFunctor C x).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
        ((Functor.const (Opens X)ᵒᵖ).obj M)) :=
  (rfl)

/-- On a nonempty space a constant sheaf determines its value: isomorphic constant sheaves have
isomorphic values, as their stalks at any point are. -/
theorem nonempty_iso_of_constantSheaf_iso [Nonempty X] {M N : C}
    (e : (constantSheaf (Opens.grothendieckTopology X) C).obj M ≅
      (constantSheaf (Opens.grothendieckTopology X) C).obj N) : Nonempty (M ≅ N) :=
  ⟨(stalkConstantSheafIso M (Classical.arbitrary X)).symm ≪≫
    (stalkFunctor C _).mapIso ((sheafToPresheaf _ _).mapIso e) ≪≫ stalkConstantSheafIso N _⟩

end TopCat.Sheaf
