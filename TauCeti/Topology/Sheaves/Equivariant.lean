/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Geometry.RingedSpace.PresheafedSpace
import TauCeti.CategoryTheory.Thin
import TauCeti.Topology.Sheaves.Functors

/-!
# Direct images of equivariant presheaves

Let a group `Γ` act on a space `X` together with a presheaf `Q`, as a functor
`E : SingleObj Γ ⥤ PresheafedSpace A`: each `g ∈ Γ` acts by a homeomorphism `g : X ⟶ X` and a
coefficient morphism `Q ⟶ g_* Q`, compatibly with composition. This is a `Γ`-equivariant presheaf
on `X`. Let `π : X ⟶ Y` be invariant, `g ≫ π = π` for every `g`, for instance the quotient map
`X ⟶ X/Γ`. Then `Γ` acts on the direct image `π_* Q`, where `g` acts on the sections `Q(π⁻¹ V)`
over the invariant open `π⁻¹ V` by the coefficient morphism of `g⁻¹`
(`TauCeti.Topology.pushforwardAction`).

If `Γ` is finite and any two points with the same image under `π` lie in one orbit, then the fibres
of `π` are finite (`TauCeti.Topology.finite_preimage_singleton_of_transitive`).

Mathlib's `AlgebraicGeometry.PresheafedSpace.pushforwardDiagramToColimit` builds the same direct
images, valued in the opposite category, for the colimit of the underlying spaces only; here `π`
is any invariant map.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u v w

namespace TauCeti.Topology

/-- If a finite monoid `Γ` acts on a space `X` by `T`, and any two points of `X` with the same image
under `π : X ⟶ Y` lie in one orbit, then the fibres of `π` are finite. -/
theorem finite_preimage_singleton_of_transitive {Γ : Type*} [Monoid Γ] [Finite Γ]
    (T : SingleObj Γ ⥤ TopCat.{u}) {Y : TopCat.{u}} (π : T.obj (SingleObj.star Γ) ⟶ Y)
    (htrans : ∀ x x', π x = π x' → ∃ g, T.map g x = x') (y : Y) : (π ⁻¹' {y}).Finite := by
  obtain h | ⟨x, hx⟩ := (π ⁻¹' {y}).eq_empty_or_nonempty
  · exact h ▸ Set.finite_empty
  · exact (Set.finite_range fun g : Γ ↦ T.map g x).subset fun x' hx' ↦
      htrans x x' (hx.trans hx'.symm)

variable {A : Type v} [Category.{w} A] {Γ : Type*} [Group Γ]
  (E : SingleObj Γ ⥤ PresheafedSpace.{w, v, u} A)
  {Y : TopCat.{u}} (π : (E.obj (SingleObj.star Γ)).carrier ⟶ Y)
  (hπ : ∀ g, (E.map g).base ≫ π = π)

/-- **The action of a group on a direct image.** For an action `E` of `Γ` on a space `X` with a
presheaf `Q`, given by homeomorphisms `g : X ⟶ X` with coefficient morphisms `Q ⟶ g_* Q`, and a map
`π : X ⟶ Y` with `g ≫ π = π` for every `g`, the element `g` acts on `π_* Q`, whose sections over
`V` are those of `Q` over the invariant open `π⁻¹ V`, by the coefficient morphism `Q ⟶ (g⁻¹)_* Q`
of `g⁻¹`, followed by the identification `π_* (g⁻¹)_* Q = (g⁻¹ ≫ π)_* Q = π_* Q`. -/
@[expose, simps]
def pushforwardAction : SingleObj Γ ⥤ Y.Presheaf A where
  obj _ := (TopCat.Presheaf.pushforward A π).obj (E.obj (SingleObj.star Γ)).presheaf
  map g := (TopCat.Presheaf.pushforward A π).map
      (E.map (inv (X := SingleObj.star Γ) (Y := SingleObj.star Γ) g)).c ≫
    (TopCat.Presheaf.Pushforward.comp _ π _).inv ≫
    (TopCat.Presheaf.pushforwardEq
      (hπ (inv (X := SingleObj.star Γ) (Y := SingleObj.star Γ) g)) _).hom
  map_id X := by
    obtain rfl : X = SingleObj.star Γ := rfl
    ext V
    rw [TopCat.Presheaf.pushforward_map_comp_pushforwardEq_hom_app, IsIso.inv_id,
      PresheafedSpace.congr_app (E.map_id _), PresheafedSpace.id_c_app, NatTrans.id_app]
    -- morphisms of opens are unique, so the three restrictions compose to the identity
    exact (Functor.comp_map_comp_map_eq_self _ _ _).trans (Functor.map_eq_id _ _)
  map_comp {X Y Z} f g := by
    obtain rfl : X = SingleObj.star Γ := rfl
    obtain rfl : Y = SingleObj.star Γ := rfl
    obtain rfl : Z = SingleObj.star Γ := rfl
    ext V
    rw [TopCat.Presheaf.pushforward_map_comp_pushforwardEq_hom_app, NatTrans.comp_app,
      TopCat.Presheaf.pushforward_map_comp_pushforwardEq_hom_app,
      TopCat.Presheaf.pushforward_map_comp_pushforwardEq_hom_app]
    have h : E.map (inv (f ≫ g)) = E.map (inv g) ≫ E.map (inv f) := by
      rw [IsIso.inv_comp, E.map_comp]
    rw [PresheafedSpace.congr_app h, PresheafedSpace.comp_c_app]
    -- move the coefficient morphism of `g⁻¹` past the restriction by naturality
    simp only [TopCat.Presheaf.pushforward_obj_obj, Functor.op_obj, PresheafedSpace.comp_base,
      Opens.map_comp_obj, Category.assoc, NatTrans.naturality_assoc,
      TopCat.Presheaf.pushforward_obj_map]
    -- morphisms of opens are unique, so the remaining restrictions agree
    exact congrArg (_ ≫ _ ≫ ·) (Functor.map_comp_map_eq_map_comp_map _ _ _ _ _)

/-- The action on the direct image on sections: `g` acts on `Q(π⁻¹ V)` by the coefficient
morphism of `g⁻¹`, followed by the restriction along `π⁻¹ V = g ⁻¹' (π⁻¹ V)`. -/
theorem pushforwardAction_map_app (g : SingleObj.star Γ ⟶ SingleObj.star Γ) (V : (Opens Y)ᵒᵖ) :
    ((pushforwardAction E π hπ).map g).app V =
      (E.map (inv g)).c.app (op ((Opens.map π).obj V.unop)) ≫
        (E.obj (SingleObj.star Γ)).presheaf.map
          (eqToHom (congrArg (fun f ↦ (Opens.map f).op.obj V) (hπ (inv g)))) := by
  rw [pushforwardAction_map, TopCat.Presheaf.pushforward_map_comp_pushforwardEq_hom_app]

end TauCeti.Topology
