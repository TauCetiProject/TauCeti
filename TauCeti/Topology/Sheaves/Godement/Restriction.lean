/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Godement.Basic
public import TauCeti.Topology.Sheaves.Stalks.Pullback
import TauCeti.CategoryTheory.EqToHom

/-!
# The Godement sheaf of a restriction to an open subspace

Let `f : Y ⟶ X` be an open embedding. This file identifies the restriction to `Y` of the Godement
sheaf `∏ₓ (iₓ)_* Fₓ` of a sheaf `F` on `X` with the Godement sheaf of the restriction of `F`. The
factor at a point `f y` restricts to the skyscraper sheaf at `y`, whose value is the stalk of the
restriction of `F` at `y`. The factors at the points outside `Y` restrict to terminal sheaves, so
they do not contribute to the product.

The isomorphism is natural in `F` and is compatible with the canonical morphisms from `F` and from
its restriction to their Godement sheaves.

## Main definitions

* `Topology.IsOpenEmbedding.godementFactorIso`: the restriction of a single factor of the Godement
  sheaf.
* `Topology.IsOpenEmbedding.godementCompSheafPullbackIso`: the restriction of the Godement sheaf.

## Main results

* `Topology.IsOpenEmbedding.godementFactorIso_hom` and
  `Topology.IsOpenEmbedding.godementFactorIso_naturality`: formula and naturality of the factor
  isomorphism.
* `Topology.IsOpenEmbedding.godementCompSheafPullbackIso_hom_app_π`: the coordinates of the
  isomorphism.
* `Topology.IsOpenEmbedding.map_toGodement_app_comp_godementCompSheafPullbackIso_hom_app`:
  compatibility with `toGodement`.

## References

* The Stacks Project, Cohomology of Sheaves, Section 20.30 (Godement resolution), tag 0FKR.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology TauCeti.Topology

universe u

noncomputable section

namespace Topology.IsOpenEmbedding

variable (C : Type*) [Category.{u} C] {X Y : TopCat.{u}} {f : Y ⟶ X} (hf : IsOpenEmbedding f)

section Factor

variable [HasColimits C] [HasTerminal C]

open scoped Classical in
private def godementFactorNatIso (y : Y) :
    (TopCat.Sheaf.forget C X ⋙ TopCat.Presheaf.stalkFunctor C (f y)) ⋙
      skyscraperSheafFunctor (f y) ⋙ hf.sheafPullback C ≅
    (hf.sheafPullback C ⋙ TopCat.Sheaf.forget C Y ⋙ TopCat.Presheaf.stalkFunctor C y) ⋙
      skyscraperSheafFunctor y :=
  Functor.isoWhiskerLeft _ (hf.skyscraperSheafFunctorCompSheafPullbackIso C y) ≪≫
    Functor.isoWhiskerRight (hf.sheafPullbackCompStalkFunctorIso C y).symm _

open scoped Classical in
/-- The restriction to `Y` of the factor at `f y` of the Godement sheaf of `F` is the factor at `y`
of the Godement sheaf of the restriction of `F`. -/
def godementFactorIso (F : X.Sheaf C) (y : Y) :
    (hf.sheafPullback C).obj ((skyscraperSheafFunctor (f y)).obj (F.presheaf.stalk (f y))) ≅
      (skyscraperSheafFunctor y).obj (((hf.sheafPullback C).obj F).presheaf.stalk y) :=
  (hf.godementFactorNatIso C y).app F

open scoped Classical in
/-- Formula for the forward morphism of `godementFactorIso`. -/
theorem godementFactorIso_hom (F : X.Sheaf C) (y : Y) :
    (hf.godementFactorIso C F y).hom =
      (hf.skyscraperSheafFunctorCompSheafPullbackIso C y).hom.app (F.presheaf.stalk (f y)) ≫
        (skyscraperSheafFunctor y).map ((hf.sheafPullbackCompStalkFunctorIso C y).inv.app F) := by
  rfl

open scoped Classical in
/-- Naturality of `godementFactorIso` with respect to morphisms of sheaves. -/
theorem godementFactorIso_naturality {F G : X.Sheaf C} (α : F ⟶ G) (y : Y) :
    (hf.sheafPullback C).map ((skyscraperSheafFunctor (f y)).map
        ((TopCat.Presheaf.stalkFunctor C (f y)).map α.hom)) ≫ (hf.godementFactorIso C G y).hom =
      (hf.godementFactorIso C F y).hom ≫ (skyscraperSheafFunctor y).map
        ((TopCat.Presheaf.stalkFunctor C y).map ((hf.sheafPullback C).map α).hom) := by
  exact (hf.godementFactorNatIso C y).hom.naturality α

open scoped Classical in
/-- The factor comparison intertwines the units of the stalk–skyscraper adjunctions. -/
@[reassoc (attr := simp)]
theorem map_unit_comp_godementFactorIso_hom (F : X.Sheaf C) (y : Y) :
    (hf.sheafPullback C).map ((stalkSkyscraperSheafAdjunction (f y)).unit.app F) ≫
        (hf.godementFactorIso C F y).hom =
      (stalkSkyscraperSheafAdjunction y).unit.app ((hf.sheafPullback C).obj F) := by
  ext V
  induction V with | op V => ?_
  by_cases hV : y ∈ V
  · have h₁ := stalkSkyscraperSheafAdjunction_unit_app_hom_app (f y) F
      (U := hf.functor.obj V) ⟨y, hV, rfl⟩
    have h₂ := stalkSkyscraperSheafAdjunction_unit_app_hom_app y ((hf.sheafPullback C).obj F) hV
    have h₃ := skyscraperSheafFunctor_map_hom_app_of_mem y
      ((hf.sheafPullbackCompStalkFunctorIso C y).inv.app F) hV
    have h₄ := hf.germ_comp_sheafPullbackCompStalkFunctorIso_inv_app C y F V hV
    have h₅ := hf.skyscraperSheafFunctorCompSheafPullbackIso_hom_app_hom_app C y
      (F.presheaf.stalk (f y)) (op V)
    -- `((hf.sheafPullback C).map α).hom.app (op V)` and `godementFactorIso` match `h₁`, `h₅`, `h₃`
    -- only after unfolding `sheafPullback`, so `congrArg₂` combines the component equations.
    refine Eq.trans ?_ h₂.symm
    refine (congrArg₂ (· ≫ ·) h₁ (congrArg₂ (· ≫ ·) h₅ h₃)).trans ?_
    erw [Category.assoc, eqToHom_trans_assoc, eqToHom_trans_assoc, TauCeti.eqToHom_self_comp,
      ← Category.assoc]
    exact congrArg (· ≫ _) h₄
  · exact (isTerminalSkyscraperSheafObjObjOfNotMem hV).hom_ext _ _

end Factor

variable [HasColimits C] [HasProducts.{u} C]

open scoped Classical in
private def godementObjIso (F : X.Sheaf C) :
    (hf.sheafPullback C).obj ((godement C X).obj F) ≅
      (godement C Y).obj ((hf.sheafPullback C).obj F) :=
  (PreservesProduct.iso (hf.sheafPullback C)
      fun x ↦ (skyscraperSheafFunctor x).obj (F.presheaf.stalk x)) ≪≫
    Pi.compIsoOfInjectiveOfIsTerminal
      (fun x ↦ (hf.sheafPullback C).obj ((skyscraperSheafFunctor x).obj (F.presheaf.stalk x)))
      hf.injective (fun _ hx ↦ hf.isTerminalSheafPullbackSkyscraperSheafOfNotMemRange C hx _) ≪≫
    Pi.mapIso (hf.godementFactorIso C F)

open scoped Classical in
private theorem godementObjIso_hom_π (F : X.Sheaf C) (y : Y) :
    (hf.godementObjIso C F).hom ≫ Pi.π (fun y ↦ (skyscraperSheafFunctor y).obj
        (((hf.sheafPullback C).obj F).presheaf.stalk y)) y =
      (hf.sheafPullback C).map (Pi.π (fun x ↦ (skyscraperSheafFunctor x).obj
        (F.presheaf.stalk x)) (f y)) ≫ (hf.godementFactorIso C F y).hom := by
  simp [godementObjIso]

open scoped Classical in
/-- **The Godement sheaf commutes with restriction along an open embedding.** -/
def godementCompSheafPullbackIso :
    godement C X ⋙ hf.sheafPullback C ≅ hf.sheafPullback C ⋙ godement C Y :=
  NatIso.ofComponents (hf.godementObjIso C) fun α ↦ Pi.hom_ext _ _ fun y ↦ by
    rw [Functor.comp_map, Functor.comp_map]
    conv_lhs => erw [Category.assoc]
    conv_rhs => erw [Category.assoc]
    erw [godementObjIso_hom_π, godement_map_π]
    conv_rhs => erw [← Category.assoc, godementObjIso_hom_π, Category.assoc]
    erw [← Functor.map_comp_assoc, godement_map_π, Functor.map_comp_assoc]
    exact congrArg (_ ≫ ·) (hf.godementFactorIso_naturality C α y)

open scoped Classical in
/-- The coordinate at `y` of `godementCompSheafPullbackIso` is the restriction of the coordinate at
`f y`, up to the identification `godementFactorIso` of the factors. -/
@[reassoc (attr := simp)]
theorem godementCompSheafPullbackIso_hom_app_π (F : X.Sheaf C) (y : Y) :
    (hf.godementCompSheafPullbackIso C).hom.app F ≫ Pi.π (fun y ↦ (skyscraperSheafFunctor y).obj
        (((hf.sheafPullback C).obj F).presheaf.stalk y)) y =
      (hf.sheafPullback C).map (Pi.π (fun x ↦ (skyscraperSheafFunctor x).obj
        (F.presheaf.stalk x)) (f y)) ≫ (hf.godementFactorIso C F y).hom :=
  hf.godementObjIso_hom_π C F y

/-- `godementCompSheafPullbackIso` identifies the restriction of `F ⟶ godement C X F` with the
canonical morphism of the restriction of `F`. -/
@[reassoc (attr := simp)]
theorem map_toGodement_app_comp_godementCompSheafPullbackIso_hom_app (F : X.Sheaf C) :
    (hf.sheafPullback C).map ((toGodement C X).app F) ≫
        (hf.godementCompSheafPullbackIso C).hom.app F =
      (toGodement C Y).app ((hf.sheafPullback C).obj F) := by
  refine Pi.hom_ext _ _ fun y ↦ ?_
  erw [Category.assoc, godementCompSheafPullbackIso_hom_app_π, ← Functor.map_comp_assoc,
    toGodement_app_π, toGodement_app_π]
  exact hf.map_unit_comp_godementFactorIso_hom C F y

end Topology.IsOpenEmbedding
