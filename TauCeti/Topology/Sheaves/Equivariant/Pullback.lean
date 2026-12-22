/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Equivariant.Invariants
public import TauCeti.Topology.Sheaves.Functors
public import TauCeti.Topology.Sheaves.Stalks.Pullback
import TauCeti.CategoryTheory.Thin

/-!
# The canonical action on an inverse image

Let a group `Γ` act on a space `X`, as a functor `T : SingleObj Γ ⥤ TopCat`, and let
`π : X ⟶ Y` be invariant, `g ≫ π = π` for every `g`, for instance the quotient map `X ⟶ X/Γ`.
For a sheaf `F` on `Y`, the inverse image `π^* F` carries a canonical action of `Γ` lifting the
action on `X` (`TauCeti.Topology.pullbackAction`): a functor `SingleObj Γ ⥤ PresheafedSpace A`.
The element `g` acts by its homeomorphism of `X` and by the coefficient morphism
`π^* F ⟶ g_* π^* F` adjoint to the identification `g^* π^* F ≅ π^* F` coming from `g ≫ π = π`
(`TopCat.Sheaf.pullbackToPushforwardOfCompEq`, in `TauCeti.Topology.Sheaves.Functors`).

So `Γ` acts on the direct image `π_* π^* F` (`TauCeti.Topology.pushforwardAction`), and the unit
`F ⟶ π_* π^* F` is invariant (`TauCeti.Topology.unit_comp_pushforwardAction_pullbackAction_map`).
It induces the isomorphism of `F` with the invariants `(π_* π^* F)^Γ`, when `π` is closed and
surjective and `Γ` acts transitively on its fibres
(`TauCeti.Topology.isoLimitPushforwardActionPullbackAction`), because the unit induces the
isomorphisms `F_(π x) ≅ (π^* F)_x` of stalks
(`TopCat.Sheaf.stalkFunctor_map_unit_comp_stalkPushforward`)
and the criterion `TauCeti.Topology.isLimitPushforwardActionCone` applies. This is the first map
`F ≅ (π_* π^* F)^Γ` of Pardon's Lemma A.4.9, for the quotient map of a finite group acting on a
Hausdorff space.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, arXiv:1309.2370v6, Appendix A,
  Lemma A.4.9.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry

universe u v w

variable {A : Type v} [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [HasColimits A]
  [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]

namespace TauCeti.Topology

variable {Γ : Type w} [Group Γ] (T : SingleObj Γ ⥤ TopCat.{u}) {Y : TopCat.{u}}
  (π : T.obj (SingleObj.star Γ) ⟶ Y) (hπ : ∀ g, T.map g ≫ π = π) (F : Y.Sheaf A)

/-- The morphism of presheafed spaces given by `h` and `TopCat.Sheaf.pullbackToPushforwardOfCompEq`
is the identity when `h` is. -/
private theorem mk_pullbackToPushforwardOfCompEq_eq_id {X : TopCat.{u}} {π : X ⟶ Y} (h : X ⟶ X)
    (hh : h ≫ π = π) (e : h = 𝟙 X) :
    @Eq ((⟨X, ((TopCat.Sheaf.pullback A π).obj F).presheaf⟩ : PresheafedSpace.{u, v, u} A) ⟶
        ⟨X, ((TopCat.Sheaf.pullback A π).obj F).presheaf⟩)
      (PresheafedSpace.Hom.mk h (TopCat.Sheaf.pullbackToPushforwardOfCompEq π F h hh).hom)
      (𝟙 _) := by
  subst e
  exact congrArg (PresheafedSpace.Hom.mk _)
    (congrArg (·.hom) (TopCat.Sheaf.pullbackToPushforwardOfCompEq_id π F))

/-- The morphisms of presheafed spaces given by maps `h` and
`TopCat.Sheaf.pullbackToPushforwardOfCompEq` are compatible with composition. -/
private theorem mk_pullbackToPushforwardOfCompEq_eq_comp {X : TopCat.{u}} {π : X ⟶ Y}
    (h h₁ h₂ : X ⟶ X) (hh : h ≫ π = π) (hh₁ : h₁ ≫ π = π) (hh₂ : h₂ ≫ π = π)
    (e : h = h₁ ≫ h₂) :
    @Eq ((⟨X, ((TopCat.Sheaf.pullback A π).obj F).presheaf⟩ : PresheafedSpace.{u, v, u} A) ⟶
        ⟨X, ((TopCat.Sheaf.pullback A π).obj F).presheaf⟩)
      (PresheafedSpace.Hom.mk h (TopCat.Sheaf.pullbackToPushforwardOfCompEq π F h hh).hom)
      (CategoryStruct.comp (obj := PresheafedSpace.{u, v, u} A)
        (X := ⟨X, ((TopCat.Sheaf.pullback A π).obj F).presheaf⟩)
        (Y := ⟨X, ((TopCat.Sheaf.pullback A π).obj F).presheaf⟩)
        (Z := ⟨X, ((TopCat.Sheaf.pullback A π).obj F).presheaf⟩)
        (PresheafedSpace.Hom.mk h₁ (TopCat.Sheaf.pullbackToPushforwardOfCompEq π F h₁ hh₁).hom)
        (PresheafedSpace.Hom.mk h₂
          (TopCat.Sheaf.pullbackToPushforwardOfCompEq π F h₂ hh₂).hom)) := by
  subst e
  exact congrArg (PresheafedSpace.Hom.mk _)
    (congrArg (·.hom) (TopCat.Sheaf.pullbackToPushforwardOfCompEq_comp π F h₁ h₂ hh₁ hh₂))

/-- **The canonical action on an inverse image.** For an action `T` of `Γ` on a space `X` and an
invariant map `π : X ⟶ Y`, the group `Γ` acts on `X` together with the inverse image `π^* F` of a
sheaf on `Y`: the element `g` acts by its map `X ⟶ X` and the coefficient morphism
`π^* F ⟶ g_* π^* F` of `TopCat.Sheaf.pullbackToPushforwardOfCompEq`. -/
@[expose, simps]
def pullbackAction : SingleObj Γ ⥤ PresheafedSpace.{u, v, u} A where
  obj _ := ⟨T.obj (SingleObj.star Γ), ((TopCat.Sheaf.pullback A π).obj F).presheaf⟩
  map g := ⟨T.map g, (TopCat.Sheaf.pullbackToPushforwardOfCompEq π F (T.map g) (hπ g)).hom⟩
  map_id X := by
    obtain rfl : X = SingleObj.star Γ := rfl
    exact mk_pullbackToPushforwardOfCompEq_eq_id F _ _ (T.map_id _)
  map_comp {X Y Z} f g := by
    obtain rfl : X = SingleObj.star Γ := rfl
    obtain rfl : Y = SingleObj.star Γ := rfl
    obtain rfl : Z = SingleObj.star Γ := rfl
    exact mk_pullbackToPushforwardOfCompEq_eq_comp F _ _ _ _ (hπ f) (hπ g) (T.map_comp f g)

/-- The space of `TauCeti.Topology.pullbackAction` is `X`, so it is Hausdorff when `X` is. -/
instance [T2Space (T.obj (SingleObj.star Γ))] (j : SingleObj Γ) :
    T2Space ((pullbackAction T π hπ F).obj j).carrier :=
  inferInstanceAs (T2Space (T.obj (SingleObj.star Γ)))

/-- **The unit is invariant.** The unit `F ⟶ π_* π^* F` is invariant under the action of `Γ` on
the direct image `π_* π^* F` induced by its canonical action on `π^* F`. -/
@[reassoc (attr := simp)]
theorem unit_comp_pushforwardAction_pullbackAction_map
    (g : SingleObj.star Γ ⟶ SingleObj.star Γ) :
    ((TopCat.Sheaf.pullbackPushforwardAdjunction A π).unit.app F).hom ≫
        (pushforwardAction (pullbackAction T π hπ F) π hπ).map g =
      ((TopCat.Sheaf.pullbackPushforwardAdjunction A π).unit.app F).hom := by
  refine NatTrans.ext (funext fun U ↦ ?_)
  -- `g` acts by the coefficient morphism of `g⁻¹`, which after the unit is a restriction along
  -- `π⁻¹ U = g⁻¹ (π⁻¹ U)`; the two restrictions compose to the identity
  have hg := pushforwardAction_map_app (pullbackAction T π hπ F) π hπ g U
  exact (congrArg (((TopCat.Sheaf.pullbackPushforwardAdjunction A π).unit.app F).hom.app U ≫ ·)
    hg).trans <|
    (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ _) (TopCat.Sheaf.unit_app_hom_app_comp_pullbackToPushforwardOfCompEq_hom_app π F
      (T.map (inv g)) (hπ (inv g)) U.unop)).trans
      (Functor.comp_map_comp_map_eq_self (F := ((TopCat.Sheaf.pullback A π).obj F).presheaf) _ _ _)

variable [HasLimitsOfShape (SingleObj Γ) A]
  [PreservesLimitsOfShape (SingleObj Γ) (CategoryTheory.forget A)]

/-- **A sheaf is the invariants of the direct image of its inverse image** (the first map of
Pardon's Lemma A.4.9). Let `Γ` act on a space `X`, and let `π : X ⟶ Y` be an invariant closed
surjection whose fibres are the orbits, such as the quotient map `X ⟶ X/Γ` of a finite group
acting on a Hausdorff space. Then for every sheaf `F` on `Y` the unit `F ⟶ π_* π^* F` identifies
`F` with the invariants `(π_* π^* F)^Γ` for the canonical action of `Γ` on `π^* F`. -/
def isoLimitPushforwardActionPullbackAction (hcl : IsClosedMap π)
    (hsurj : Function.Surjective π) (htrans : ∀ x x', π x = π x' → ∃ g, T.map g x = x') :
    F.presheaf ≅ limit (pushforwardAction (pullbackAction T π hπ F) π hπ) :=
  (isLimitPushforwardActionCone _ (unit_comp_pushforwardAction_pullbackAction_map T π hπ F)
    F.property ((TopCat.Sheaf.pullback A π).obj F).property hcl hsurj htrans fun x ↦ by
      -- on stalks the unit is the isomorphism `F_(π x) ≅ (π^* F)_x`
      have := ConcreteCategory.bijective_of_isIso (TopCat.Sheaf.stalkPullbackIso A π F x).hom
      rwa [← TopCat.Sheaf.stalkFunctor_map_unit_comp_stalkPushforward A π F x] at this
    ).conePointUniqueUpToIso (limit.isLimit _)

/-- The isomorphism `F ≅ (π_* π^* F)^Γ`, followed by the inclusion of the invariants, is the unit
`F ⟶ π_* π^* F`. -/
@[reassoc (attr := simp)]
theorem isoLimitPushforwardActionPullbackAction_hom_π (hcl : IsClosedMap π)
    (hsurj : Function.Surjective π) (htrans : ∀ x x', π x = π x' → ∃ g, T.map g x = x')
    (j : SingleObj Γ) :
    (isoLimitPushforwardActionPullbackAction T π hπ F hcl hsurj htrans).hom ≫
        limit.π (pushforwardAction (pullbackAction T π hπ F) π hπ) j =
      ((TopCat.Sheaf.pullbackPushforwardAdjunction A π).unit.app F).hom :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ j

end TauCeti.Topology

end
