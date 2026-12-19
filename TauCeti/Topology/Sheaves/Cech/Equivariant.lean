/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Cech.Functoriality
public import TauCeti.Topology.Sheaves.Equivariant
import TauCeti.CategoryTheory.Thin

/-!
# Čech cohomology of equivariant presheaves

Let a group `Γ` act on a space `X` together with a presheaf `Q`, as a functor
`E : SingleObj Γ ⥤ PresheafedSpace A`: each `g ∈ Γ` acts by a homeomorphism `g : X ⟶ X` and a
coefficient morphism `Q ⟶ g_* Q`, compatibly with composition. This is a `Γ`-equivariant presheaf
on `X`. Then `Γ` acts on the Čech cohomology `Hⁿ(X; Q)`, where `g` acts by pullback along `g⁻¹`
with its coefficient morphism (`TauCeti.Topology.cechCohomologyAction`).

For a map `π : X ⟶ Y` that is invariant, `g ≫ π = π` for every `g`, pullback
`Hⁿ(Y; π_* Q) ⟶ Hⁿ(X; Q)` along `π` intertwines this action with the action of `Γ` on the direct
image `π_* Q` (`TauCeti.Topology.pushforwardAction`, from
`TauCeti/Topology/Sheaves/Equivariant.lean`):
`TauCeti.Topology.cechCohomology_map_pushforwardAction_map_comp_cechCohomologyPullback`.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry

universe u v w

namespace TauCeti.Topology

variable {A : Type v} [Category.{w} A] {Γ : Type*} [Group Γ]
  (E : SingleObj Γ ⥤ PresheafedSpace.{w, v, u} A)

section Action

variable [Preadditive A] [HasProducts.{u} A] [CategoryWithHomology A]
  [HasColimitsOfShape (PointOpenCover (E.obj (SingleObj.star Γ)).carrier) A] (n : ℕ)

/-- **The action of a group on the Čech cohomology of an equivariant presheaf.** An action
`E : SingleObj Γ ⥤ PresheafedSpace A` of a group `Γ` on a space `X` with a presheaf `Q` consists
of homeomorphisms `g : X ⟶ X` with coefficient morphisms `Q ⟶ g_* Q`; then `g` acts on
`Hⁿ(X; Q)` by pullback along `g⁻¹`. -/
@[expose, simps]
def cechCohomologyAction : SingleObj Γ ⥤ A where
  obj _ := (cechCohomology (E.obj (SingleObj.star Γ)).carrier A n).obj
    (E.obj (SingleObj.star Γ)).presheaf
  map g := TopCat.Hom.cechCohomologyPullback
    (E.map (inv (X := SingleObj.star Γ) (Y := SingleObj.star Γ) g)).base n
    (E.map (inv (X := SingleObj.star Γ) (Y := SingleObj.star Γ) g)).c
  map_id X := by
    obtain rfl : X = SingleObj.star Γ := rfl
    rw [IsIso.inv_id, E.map_id]
    -- transport the coefficient morphism of `𝟙 (E.obj _)` along `(𝟙 _).base = 𝟙 X`
    have hc : PresheafedSpace.Hom.c (𝟙 (E.obj (SingleObj.star Γ))) ≫
        (TopCat.Presheaf.pushforwardEq (PresheafedSpace.id_base _) _).hom =
          (TopCat.Presheaf.Pushforward.id _).inv := by
      ext U
      rw [NatTrans.comp_app, PresheafedSpace.id_c_app, TopCat.Presheaf.pushforwardEq_hom_app,
        TopCat.Presheaf.Pushforward.id_inv_app]
      -- morphisms of opens are unique, so the two restrictions compose to the identity
      exact (Functor.map_comp_map_eq _ _ _ (𝟙 U)).trans (CategoryTheory.Functor.map_id _ _)
    rw [TopCat.Hom.cechCohomologyPullback_congr _ n _ (PresheafedSpace.id_base _), hc,
      TopCat.Hom.cechCohomologyPullback_id]
  map_comp {X Y Z} f g := by
    obtain rfl : X = SingleObj.star Γ := rfl
    obtain rfl : Y = SingleObj.star Γ := rfl
    obtain rfl : Z = SingleObj.star Γ := rfl
    rw [IsIso.inv_comp, E.map_comp]
    refine Eq.trans ?_ (TopCat.Hom.cechCohomologyPullback_comp (E.map (inv g)).base n
      (E.map (inv g)).c (E.map (inv f)).base (E.map (inv f)).c)
    have hc : (E.map (inv g) ≫ E.map (inv f)).c = (E.map (inv f)).c ≫
        (TopCat.Presheaf.pushforward A (E.map (inv f)).base).map (E.map (inv g)).c ≫
          (TopCat.Presheaf.Pushforward.comp (E.map (inv g)).base (E.map (inv f)).base _).inv := by
      ext U
      simp
    -- the base of a composite of presheafed spaces is the composite of the bases
    exact congrArg (TopCat.Hom.cechCohomologyPullback _ n) hc

end Action

section Equivariance

variable [Preadditive A] [HasProducts.{u} A] [CategoryWithHomology A] {Y : TopCat.{u}}
  (π : (E.obj (SingleObj.star Γ)).carrier ⟶ Y)
  (hπ : ∀ g, (E.map g).base ≫ π = π)
  [HasColimitsOfShape (PointOpenCover (E.obj (SingleObj.star Γ)).carrier) A]
  [HasColimitsOfShape (PointOpenCover Y) A] (n : ℕ)

/-- **Pullback along an invariant map is equivariant.** Pullback `Hⁿ(Y; π_* Q) ⟶ Hⁿ(X; Q)` along
`π` intertwines the action of `Γ` on `π_* Q` with its action on `Hⁿ(X; Q)` by pullback. -/
@[reassoc]
theorem cechCohomology_map_pushforwardAction_map_comp_cechCohomologyPullback
    (g : SingleObj.star Γ ⟶ SingleObj.star Γ) :
    (cechCohomology Y A n).map ((pushforwardAction E π hπ).map g) ≫
        TopCat.Hom.cechCohomologyPullback π n
          (𝟙 ((TopCat.Presheaf.pushforward A π).obj (E.obj (SingleObj.star Γ)).presheaf)) =
      TopCat.Hom.cechCohomologyPullback π n
          (𝟙 ((TopCat.Presheaf.pushforward A π).obj (E.obj (SingleObj.star Γ)).presheaf)) ≫
        (cechCohomologyAction E n).map g := by
  -- the objects of `pushforwardAction E π hπ` are `π_* Q` only by unfolding: state the type once
  calc ((cechCohomology Y A n).map ((pushforwardAction E π hπ).map g) ≫
        TopCat.Hom.cechCohomologyPullback π n (𝟙 _) :
          (cechCohomology Y A n).obj
              ((TopCat.Presheaf.pushforward A π).obj (E.obj (SingleObj.star Γ)).presheaf) ⟶
            (cechCohomology _ A n).obj (E.obj (SingleObj.star Γ)).presheaf)
      -- absorb the action of `g` on `π_* Q` into the coefficient morphism, and unfold it
      _ = TopCat.Hom.cechCohomologyPullback π n
          ((𝟙 _ ≫ (TopCat.Presheaf.pushforward A π).map (E.map (inv g)).c ≫
            (TopCat.Presheaf.Pushforward.comp (E.map (inv g)).base π _).inv) ≫
              (TopCat.Presheaf.pushforwardEq (hπ (inv g)) _).hom) :=
        (TopCat.Hom.cechCohomology_map_comp_cechCohomologyPullback π n _ _).trans <|
          congrArg (TopCat.Hom.cechCohomologyPullback π n) <| by
            rw [pushforwardAction_map]
            -- the trailing `𝟙` is at the folded object, so it is cancelled by a term
            exact (Category.comp_id _).trans (by rw [Category.id_comp, Category.assoc])
      -- pulling back along `π` is pulling back along `g⁻¹ ≫ π = π`
      _ = TopCat.Hom.cechCohomologyPullback ((E.map (inv g)).base ≫ π) n
          (𝟙 _ ≫ (TopCat.Presheaf.pushforward A π).map (E.map (inv g)).c ≫
            (TopCat.Presheaf.Pushforward.comp (E.map (inv g)).base π _).inv) :=
        (TopCat.Hom.cechCohomologyPullback_congr _ n _ (hπ (inv g))).symm
      -- which is pulling back along `π` and then along `g⁻¹`
      _ = _ := TopCat.Hom.cechCohomologyPullback_comp _ n _ π _

end Equivariance

end TauCeti.Topology
