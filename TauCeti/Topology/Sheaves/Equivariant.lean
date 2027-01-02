/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Geometry.RingedSpace.PresheafedSpace
public import TauCeti.Topology.Sheaves.Pushforward.End

import TauCeti.Geometry.RingedSpace.PresheafedSpace.Basic

/-!
# Direct images of equivariant presheaves

Let a group `Γ` act on a space `X` together with a presheaf `Q`, as a functor
`E : SingleObj Γ ⥤ PresheafedSpace A`: each `g ∈ Γ` acts by a homeomorphism `g : X ⟶ X` and a
coefficient morphism `Q ⟶ g_* Q`, compatibly with composition. This is a `Γ`-equivariant presheaf
on `X`. Let `π : X ⟶ Y` be invariant, `g ≫ π = π` for every `g`, for instance the quotient map
`X ⟶ X/Γ`. Then `Γ` acts on the direct image `π_* Q`, where `g` acts on the sections `Q(π⁻¹ V)`
over the invariant open `π⁻¹ V` by the coefficient morphism of `g⁻¹`
(`TauCeti.Topology.pushforwardAction`). A morphism `u : F ⟶ π_* Q` from a presheaf `F` on `Y`
which is invariant, `u ≫ g = u` for every `g`, is a cone over this action
(`TauCeti.Topology.pushforwardActionCone`).

Mathlib's `AlgebraicGeometry.PresheafedSpace.pushforwardDiagramToColimit` builds the same direct
images, valued in the opposite category, for the colimit of the underlying spaces only; here `π`
is any invariant map.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u v w

namespace TauCeti.Topology

variable {A : Type v} [Category.{w} A] {Γ : Type*} [Group Γ]
  (E : SingleObj Γ ⥤ PresheafedSpace.{w, v, u} A)
  {Y : TopCat.{u}} (π : (E.obj (SingleObj.star Γ)).carrier ⟶ Y)
  (hπ : ∀ g, (E.map g).base ≫ π = π)

/-- **The action of a group on a direct image.** For an action `E` of `Γ` on a space `X` with a
presheaf `Q`, given by homeomorphisms `g : X ⟶ X` with coefficient morphisms `Q ⟶ g_* Q`, and a map
`π : X ⟶ Y` with `g ≫ π = π` for every `g`, the element `g` acts on `π_* Q`, whose sections over
`V` are those of `Q` over the invariant open `π⁻¹ V`, by the coefficient morphism `Q ⟶ (g⁻¹)_* Q`
of `g⁻¹`, followed by the identification `π_* (g⁻¹)_* Q = (g⁻¹ ≫ π)_* Q = π_* Q`: this is
`TopCat.Presheaf.pushforwardEnd`. -/
@[expose, simps]
def pushforwardAction : SingleObj Γ ⥤ Y.Presheaf A where
  obj _ := (TopCat.Presheaf.pushforward A π).obj (E.obj (SingleObj.star Γ)).presheaf
  map g := TopCat.Presheaf.pushforwardEnd
    ((Category.id_comp π).trans
      (hπ (inv (X := SingleObj.star Γ) (Y := SingleObj.star Γ) g)).symm)
    (E.map (inv (X := SingleObj.star Γ) (Y := SingleObj.star Γ) g)).c
  map_id X := by
    obtain rfl : X = SingleObj.star Γ := rfl
    have h (f : E.obj (SingleObj.star Γ) ⟶ E.obj (SingleObj.star Γ)) (hf : f = 𝟙 _)
        (w : 𝟙 _ ≫ π = f.base ≫ π) : TopCat.Presheaf.pushforwardEnd w f.c = 𝟙 _ := by
      subst hf
      rw [PresheafedSpace.id_c_eq_pushforwardId_inv]
      -- the base map of the identity is the identity, by definition
      exact TopCat.Presheaf.pushforwardEnd_id w _
    exact h _ (by rw [IsIso.inv_id, E.map_id]) _
  map_comp {X Y Z} f g := by
    obtain rfl : X = SingleObj.star Γ := rfl
    obtain rfl : Y = SingleObj.star Γ := rfl
    obtain rfl : Z = SingleObj.star Γ := rfl
    have h (a b c : E.obj (SingleObj.star Γ) ⟶ E.obj (SingleObj.star Γ)) (hc : c = b ≫ a)
        (wa : 𝟙 _ ≫ π = a.base ≫ π) (wb : 𝟙 _ ≫ π = b.base ≫ π) (wc : 𝟙 _ ≫ π = c.base ≫ π) :
        TopCat.Presheaf.pushforwardEnd wc c.c =
          TopCat.Presheaf.pushforwardEnd wa a.c ≫ TopCat.Presheaf.pushforwardEnd wb b.c := by
      subst hc
      rw [PresheafedSpace.comp_c_eq_comp_pushforwardComp_inv]
      -- the base map of a composite is the composite of the base maps, by definition
      exact TopCat.Presheaf.pushforwardEnd_comp wb wa wc b.c a.c
    exact h _ _ _ (by rw [IsIso.inv_comp, E.map_comp]) _ _ _

/-- The action of `g` on `π_* Q` is the direct image of the coefficient morphism of `g⁻¹`, followed
by the identifications `π_* (g⁻¹)_* Q = (g⁻¹ ≫ π)_* Q = π_* Q`. The identities on both sides are
those that the composition laws for pullbacks in Čech cohomology produce. -/
theorem pushforwardAction_map_comp_id (g : SingleObj.star Γ ⟶ SingleObj.star Γ) :
    (pushforwardAction E π hπ).map g ≫
        𝟙 ((TopCat.Presheaf.pushforward A π).obj (E.obj (SingleObj.star Γ)).presheaf) =
      (𝟙 _ ≫ (TopCat.Presheaf.pushforward A π).map (E.map (inv g)).c ≫
        (TopCat.Presheaf.Pushforward.comp (E.map (inv g)).base π _).inv) ≫
          (TopCat.Presheaf.pushforwardEq (hπ (inv g)) _).hom := by
  rw [pushforwardAction_map]
  -- the objects of `pushforwardAction E π hπ` are `π_* Q` only by unfolding, so the trailing `𝟙` is
  -- cancelled by a term
  exact (Category.comp_id _).trans ((TopCat.Presheaf.pushforwardEnd_def _ _).trans
    ((congrArg (· ≫ _) (Category.id_comp _)).trans (Category.assoc _ _ _)).symm)

/-- The action on the direct image on sections: `g` acts on `Q(π⁻¹ V)` by the coefficient
morphism of `g⁻¹`, followed by the restriction along `π⁻¹ V = g ⁻¹' (π⁻¹ V)`. -/
theorem pushforwardAction_map_app (g : SingleObj.star Γ ⟶ SingleObj.star Γ) (V : (Opens Y)ᵒᵖ) :
    ((pushforwardAction E π hπ).map g).app V =
      (E.map (inv g)).c.app (op ((Opens.map π).obj V.unop)) ≫
        (E.obj (SingleObj.star Γ)).presheaf.map
          (eqToHom (congrArg (fun f ↦ (Opens.map f).op.obj V) (hπ (inv g)))) := by
  rw [pushforwardAction_map, TopCat.Presheaf.pushforwardEnd_app]
  exact congrArg (_ ≫ (E.obj (SingleObj.star Γ)).presheaf.map ·) (Subsingleton.elim _ _)

/-- **An invariant morphism to a direct image is a cone over the action.** A morphism
`u : F ⟶ π_* Q` with `u ≫ g = u` for every `g`, for the action of `Γ` on `π_* Q`, is a cone with
vertex `F` over that action. -/
@[expose, simps]
def pushforwardActionCone {F : Y.Presheaf A}
    (u : F ⟶ (TopCat.Presheaf.pushforward A π).obj (E.obj (SingleObj.star Γ)).presheaf)
    (hu : ∀ g : SingleObj.star Γ ⟶ SingleObj.star Γ, u ≫ (pushforwardAction E π hπ).map g = u) :
    Limits.Cone (pushforwardAction E π hπ) where
  pt := F
  π :=
    { app _ := u
      naturality X Y g := by
        obtain rfl : X = SingleObj.star Γ := rfl
        obtain rfl : Y = SingleObj.star Γ := rfl
        exact (Category.id_comp u).trans (hu g).symm }

end TauCeti.Topology
