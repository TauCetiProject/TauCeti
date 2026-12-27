/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import TauCeti.Topology.Sheaves.Functors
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
(`TopCat.Sheaf.nonempty_iso_of_constantSheaf_iso`). Since the inverse image of a constant sheaf is
constant with the same value, the inverse image of the constant sheaf with value `M` on a nonempty
space is the constant sheaf with value `N` exactly when `M ≅ N`
(`TopCat.Sheaf.nonempty_pullback_constantSheaf_iso_iff`): restriction to a nonempty subset keeps
the value of a constant sheaf.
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

/-- `TopCat.Presheaf.stalkConstIso` is natural in the value of the constant presheaf. -/
@[reassoc]
theorem stalkFunctor_map_const_map_comp_stalkConstIso_hom {M N : C} (f : M ⟶ N) (x : X) :
    (stalkFunctor C x).map ((Functor.const (Opens X)ᵒᵖ).map f) ≫ (stalkConstIso N x).hom =
      (stalkConstIso M x).hom ≫ f := by
  refine stalk_hom_ext _ fun U hx ↦ ?_
  rw [stalkFunctor_map_germ_assoc, germ_stalkConstIso_hom, germ_stalkConstIso_hom_assoc]
  simp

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

/-- Taking the stalk at `x` is a retraction of the constant sheaf functor: the isomorphisms
`TopCat.Sheaf.stalkConstantSheafIso` as a natural isomorphism. -/
def constantSheafCompStalkFunctorIso (x : X) :
    constantSheaf (Opens.grothendieckTopology X) C ⋙ forget C X ⋙ stalkFunctor C x ≅ 𝟭 C :=
  (NatIso.ofComponents (fun M ↦ (stalkConstantSheafIso M x).symm) fun {M N} f ↦ by
    have h : f ≫ (stalkConstIso N x).inv = (stalkConstIso M x).inv ≫
        (stalkFunctor C x).map ((Functor.const (Opens X)ᵒᵖ).map f) := by
      rw [Iso.comp_inv_eq, Category.assoc, stalkFunctor_map_const_map_comp_stalkConstIso_hom,
        Iso.inv_hom_id_assoc]
    have h' := ((stalkFunctor C x).map_comp _ _).symm.trans <|
      (congrArg (stalkFunctor C x).map (CategoryTheory.toSheafify_naturality
        (Opens.grothendieckTopology X) ((Functor.const (Opens X)ᵒᵖ).map f))).trans
          ((stalkFunctor C x).map_comp _ _)
    simp only [Iso.symm_hom, stalkConstantSheafIso_inv, Functor.id_map]
    -- `constantSheaf` is a sheafification only after unfolding, so `rw [h']` cannot match and the
    -- two naturality squares are composed as terms
    exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) h).trans <|
      (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) h').trans
        (Category.assoc _ _ _).symm).symm

@[simp]
theorem constantSheafCompStalkFunctorIso_hom_app (x : X) (M : C) :
    (constantSheafCompStalkFunctorIso x).hom.app M = (stalkConstantSheafIso M x).hom :=
  (rfl)

@[simp]
theorem constantSheafCompStalkFunctorIso_inv_app (x : X) (M : C) :
    (constantSheafCompStalkFunctorIso x).inv.app M = (stalkConstantSheafIso M x).inv :=
  (rfl)

/-- On a nonempty space a constant sheaf determines its value: isomorphic constant sheaves have
isomorphic values, as their stalks at any point are. -/
theorem nonempty_iso_of_constantSheaf_iso [Nonempty X] {M N : C}
    (e : (constantSheaf (Opens.grothendieckTopology X) C).obj M ≅
      (constantSheaf (Opens.grothendieckTopology X) C).obj N) : Nonempty (M ≅ N) :=
  ⟨(stalkConstantSheafIso M (Classical.arbitrary X)).symm ≪≫
    (stalkFunctor C _).mapIso ((sheafToPresheaf _ _).mapIso e) ≪≫ stalkConstantSheafIso N _⟩

end TopCat.Sheaf

namespace TopCat.Sheaf

variable {A : Type*} [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
variable [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [HasColimits A]
variable [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
variable [PreservesFilteredColimits (CategoryTheory.forget A)]
variable [(CategoryTheory.forget A).ReflectsIsomorphisms]

/-- On a nonempty space, the inverse image of the constant sheaf with value `M` is the constant
sheaf with value `N` exactly when `M ≅ N`. Thus the restriction of a constant sheaf to a nonempty
subset has the same value, and no other. -/
theorem nonempty_pullback_constantSheaf_iso_iff {X Y : TopCat.{u}} (f : Y ⟶ X) [Nonempty Y]
    (M N : A) :
    Nonempty ((pullback A f).obj ((constantSheaf (Opens.grothendieckTopology X) A).obj M) ≅
      (constantSheaf (Opens.grothendieckTopology Y) A).obj N) ↔ Nonempty (M ≅ N) :=
  -- `TopCat.Sheaf.pullback _ f` is by definition the sheaf pullback along `Opens.map f`.
  ⟨fun ⟨e⟩ ↦ nonempty_iso_of_constantSheaf_iso
      (((Opens.map f).sheafPullbackConstantSheafIso A _ _ M).symm ≪≫ e),
    fun ⟨e⟩ ↦ ⟨(Opens.map f).sheafPullbackConstantSheafIso A _ _ M ≪≫
      (constantSheaf _ _).mapIso e⟩⟩

end TopCat.Sheaf
