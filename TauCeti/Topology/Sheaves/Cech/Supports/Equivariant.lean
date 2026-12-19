/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Cech.Supports.Pullback
public import TauCeti.Topology.Sheaves.Cech.Equivariant
import TauCeti.CategoryTheory.Thin

/-!
# Čech cohomology with compact supports of equivariant presheaves

Let a group `Γ` act on a Hausdorff space `X` together with a presheaf `Q`, as a functor
`E : SingleObj Γ ⥤ PresheafedSpace A`: each `g ∈ Γ` acts by a homeomorphism `g : X ⟶ X` and a
coefficient morphism `Q ⟶ g_* Q`, compatibly with composition. A homeomorphism is a proper map, so
`Γ` acts on the Čech cohomology with compact supports `Hⁿ_c(X; Q)`, where `g` acts by the pullback
with compact supports along `g⁻¹` with its coefficient morphism
(`TauCeti.Topology.compactSupportCechCohomologyAction`). This is the compactly supported
counterpart of `TauCeti.Topology.cechCohomologyAction`, and forgetting the supports intertwines
the two actions (`TauCeti.Topology.compactSupportCechCohomologyAction_map_comp_toCech`).

For a proper map `π : X ⟶ Y` that is invariant, `g ≫ π = π` for every `g`, the pullback with
compact supports `Hⁿ_c(Y; π_* Q) ⟶ Hⁿ_c(X; Q)` along `π` intertwines this action with the action of
`Γ` on the direct image `π_* Q` (`TauCeti.Topology.pushforwardAction`):
`TauCeti.Topology.compactSupportCechCohomology_map_pushforwardAction_map_comp_pullback`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, arXiv:1309.2370v6, Appendix A,
  Definition A.4.21 and Lemma A.4.9.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry

universe u v w

namespace TauCeti.Topology

variable {A : Type v} [Category.{w} A] {Γ : Type*} [Group Γ]
  (E : SingleObj Γ ⥤ PresheafedSpace.{w, v, u} A)

/-- The map of spaces by which an element of a group acts is proper: it is a homeomorphism. -/
theorem isProperMap_map_base (g : SingleObj.star Γ ⟶ SingleObj.star Γ) :
    IsProperMap (E.map g).base :=
  ((TopCat.isIso_iff_isHomeomorph _).1 inferInstance).isProperMap

section Action

variable [Preadditive A] [HasKernels A] [HasProducts.{u} A] [CategoryWithHomology A]
  [HasColimitsOfShape (PointOpenCover (E.obj (SingleObj.star Γ)).carrier) A]
  [T2Space (E.obj (SingleObj.star Γ)).carrier]
  [HasColimitsOfShape (Compacts (E.obj (SingleObj.star Γ)).carrier) A] (n : ℕ)

/-- **The action of a group on the Čech cohomology with compact supports of an equivariant
presheaf.** An action `E : SingleObj Γ ⥤ PresheafedSpace A` of a group `Γ` on a Hausdorff space `X`
with a presheaf `Q` consists of homeomorphisms `g : X ⟶ X` with coefficient morphisms
`Q ⟶ g_* Q`; then `g` acts on `Hⁿ_c(X; Q)` by the pullback with compact supports along the proper
map `g⁻¹`. -/
@[expose, simps]
def compactSupportCechCohomologyAction : SingleObj Γ ⥤ A where
  obj _ := (compactSupportCechCohomology (E.obj (SingleObj.star Γ)).carrier A n).obj
    (E.obj (SingleObj.star Γ)).presheaf
  map g := TopCat.Hom.compactSupportCechCohomologyPullback
    (E.map (inv (X := SingleObj.star Γ) (Y := SingleObj.star Γ) g)).base n
    (E.map (inv (X := SingleObj.star Γ) (Y := SingleObj.star Γ) g)).c
    (isProperMap_map_base E _)
  map_id X := by
    obtain rfl : X = SingleObj.star Γ := rfl
    rw [IsIso.inv_id]
    -- generalize the properness proof, so that `E.map (𝟙 _)` can also be rewritten in its type
    generalize isProperMap_map_base E (𝟙 _) = hp
    revert hp
    rw [E.map_id]
    intro hp
    -- transport the coefficient morphism of `𝟙 (E.obj _)` along `(𝟙 _).base = 𝟙 X`
    have hc : PresheafedSpace.Hom.c (𝟙 (E.obj (SingleObj.star Γ))) ≫
        (TopCat.Presheaf.pushforwardEq (PresheafedSpace.id_base _) _).hom =
          (TopCat.Presheaf.Pushforward.id _).inv := by
      ext U
      rw [NatTrans.comp_app, PresheafedSpace.id_c_app, TopCat.Presheaf.pushforwardEq_hom_app,
        TopCat.Presheaf.Pushforward.id_inv_app]
      -- morphisms of opens are unique, so the two restrictions compose to the identity
      exact (Functor.map_comp_map_eq _ _ _ (𝟙 U)).trans (CategoryTheory.Functor.map_id _ _)
    rw [TopCat.Hom.compactSupportCechCohomologyPullback_congr _ n _ (PresheafedSpace.id_base _),
      hc, TopCat.Hom.compactSupportCechCohomologyPullback_id]
  map_comp {X Y Z} f g := by
    obtain rfl : X = SingleObj.star Γ := rfl
    obtain rfl : Y = SingleObj.star Γ := rfl
    obtain rfl : Z = SingleObj.star Γ := rfl
    rw [IsIso.inv_comp]
    -- as for `map_id`, generalize the properness proof to rewrite `E.map (inv g ≫ inv f)`
    generalize isProperMap_map_base E (inv g ≫ inv f) = hp
    revert hp
    rw [E.map_comp]
    intro hp
    refine Eq.trans ?_ (TopCat.Hom.compactSupportCechCohomologyPullback_comp
      (E.map (inv g)).base n (E.map (inv g)).c (E.map (inv f)).base (E.map (inv f)).c
      (isProperMap_map_base E (inv g)) (isProperMap_map_base E (inv f)) hp)
    have hc : (E.map (inv g) ≫ E.map (inv f)).c = (E.map (inv f)).c ≫
        (TopCat.Presheaf.pushforward A (E.map (inv f)).base).map (E.map (inv g)).c ≫
          (TopCat.Presheaf.Pushforward.comp (E.map (inv g)).base (E.map (inv f)).base _).inv := by
      ext U
      simp
    -- the base of a composite of presheafed spaces is the composite of the bases
    exact congrArg (fun c ↦ TopCat.Hom.compactSupportCechCohomologyPullback _ n c _) hc

/-- **Forgetting the compact supports is equivariant.** The map `Hⁿ_c(X; Q) ⟶ Hⁿ(X; Q)` intertwines
the actions of `Γ` by pullback. -/
@[reassoc]
theorem compactSupportCechCohomologyAction_map_comp_toCech
    (g : SingleObj.star Γ ⟶ SingleObj.star Γ) :
    (compactSupportCechCohomologyAction E n).map g ≫
        (compactSupportCechCohomologyToCech _ A n).app (E.obj (SingleObj.star Γ)).presheaf =
      (compactSupportCechCohomologyToCech _ A n).app (E.obj (SingleObj.star Γ)).presheaf ≫
        (cechCohomologyAction E n).map g :=
  TopCat.Hom.compactSupportCechCohomologyPullback_comp_compactSupportCechCohomologyToCech_app _ n
    _ _

end Action

section Equivariance

variable [Preadditive A] [HasKernels A] [HasProducts.{u} A] [CategoryWithHomology A]
  {Y : TopCat.{u}} (π : (E.obj (SingleObj.star Γ)).carrier ⟶ Y)
  (hπ : ∀ g, (E.map g).base ≫ π = π)
  [HasColimitsOfShape (PointOpenCover (E.obj (SingleObj.star Γ)).carrier) A]
  [HasColimitsOfShape (PointOpenCover Y) A] [T2Space (E.obj (SingleObj.star Γ)).carrier]
  [T2Space Y] [HasColimitsOfShape (Compacts (E.obj (SingleObj.star Γ)).carrier) A]
  [HasColimitsOfShape (Compacts Y) A] (n : ℕ) (hπp : IsProperMap π)

/-- **Pullback with compact supports along an invariant proper map is equivariant.** Pullback
`Hⁿ_c(Y; π_* Q) ⟶ Hⁿ_c(X; Q)` along `π` intertwines the action of `Γ` on `π_* Q` with its action
on `Hⁿ_c(X; Q)` by pullback. -/
@[reassoc]
theorem compactSupportCechCohomology_map_pushforwardAction_map_comp_pullback
    (g : SingleObj.star Γ ⟶ SingleObj.star Γ) :
    (compactSupportCechCohomology Y A n).map ((pushforwardAction E π hπ).map g) ≫
        TopCat.Hom.compactSupportCechCohomologyPullback π n
          (𝟙 ((TopCat.Presheaf.pushforward A π).obj (E.obj (SingleObj.star Γ)).presheaf)) hπp =
      TopCat.Hom.compactSupportCechCohomologyPullback π n
          (𝟙 ((TopCat.Presheaf.pushforward A π).obj (E.obj (SingleObj.star Γ)).presheaf)) hπp ≫
        (compactSupportCechCohomologyAction E n).map g := by
  -- the objects of `pushforwardAction E π hπ` are `π_* Q` only by unfolding: state the type once
  calc ((compactSupportCechCohomology Y A n).map ((pushforwardAction E π hπ).map g) ≫
        TopCat.Hom.compactSupportCechCohomologyPullback π n (𝟙 _) hπp :
          (compactSupportCechCohomology Y A n).obj
              ((TopCat.Presheaf.pushforward A π).obj (E.obj (SingleObj.star Γ)).presheaf) ⟶
            (compactSupportCechCohomology _ A n).obj (E.obj (SingleObj.star Γ)).presheaf)
      -- absorb the action of `g` on `π_* Q` into the coefficient morphism, and unfold it
      _ = TopCat.Hom.compactSupportCechCohomologyPullback π n
          ((𝟙 _ ≫ (TopCat.Presheaf.pushforward A π).map (E.map (inv g)).c ≫
            (TopCat.Presheaf.Pushforward.comp (E.map (inv g)).base π _).inv) ≫
              (TopCat.Presheaf.pushforwardEq (hπ (inv g)) _).hom) hπp :=
        (TopCat.Hom.compactSupportCechCohomology_map_comp_compactSupportCechCohomologyPullback
          π n _ hπp _).trans <|
          congrArg (fun c ↦ TopCat.Hom.compactSupportCechCohomologyPullback π n c hπp) <| by
            rw [pushforwardAction_map]
            -- the trailing `𝟙` is at the folded object, so it is cancelled by a term
            exact (Category.comp_id _).trans (by rw [Category.id_comp, Category.assoc])
      -- pulling back along `π` is pulling back along `g⁻¹ ≫ π = π`
      _ = TopCat.Hom.compactSupportCechCohomologyPullback ((E.map (inv g)).base ≫ π) n
          (𝟙 _ ≫ (TopCat.Presheaf.pushforward A π).map (E.map (inv g)).c ≫
            (TopCat.Presheaf.Pushforward.comp (E.map (inv g)).base π _).inv)
          (hπp.comp (isProperMap_map_base E (inv g))) :=
        (TopCat.Hom.compactSupportCechCohomologyPullback_congr _ n _ (hπ (inv g)) _).symm
      -- which is pulling back along `π` and then along `g⁻¹`
      _ = _ := TopCat.Hom.compactSupportCechCohomologyPullback_comp _ n _ π _
        (isProperMap_map_base E (inv g)) hπp _

end Equivariance

end TauCeti.Topology
