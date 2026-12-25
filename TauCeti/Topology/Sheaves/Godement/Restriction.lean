/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.Stalks
public import TauCeti.CategoryTheory.Limits.Shapes.Products
public import TauCeti.Topology.Sheaves.Godement.Basic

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

* `TauCeti.Topology.sheafPullbackCompStalkFunctorIso`: the stalks of a restriction.
* `TauCeti.Topology.skyscraperSheafFunctorCompSheafPullbackIso`: the restriction of a skyscraper
  sheaf at a point of the image.
* `TauCeti.Topology.godementCompSheafPullbackIso`: the restriction of the Godement sheaf.

## Main results

* `TauCeti.Topology.godementCompSheafPullbackIso_hom_app_π`: the coordinates of the isomorphism.
* `TauCeti.Topology.map_toGodement_app_comp_godementCompSheafPullbackIso_hom_app`: compatibility
  with `toGodement`.

## References

* The Stacks Project, Cohomology of Sheaves, Section 20.30 (Godement resolution), tag 0FKR.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

universe u

noncomputable section

namespace TauCeti.Topology

variable (C : Type*) [Category.{u} C] {X Y : TopCat.{u}} {f : Y ⟶ X} (hf : IsOpenEmbedding f)

section Stalk

variable [HasColimits C]

/-- The stalk at `y` of the restriction of a sheaf along an open embedding `f` is its stalk at
`f y`, naturally in the sheaf. -/
def sheafPullbackCompStalkFunctorIso (y : Y) :
    hf.sheafPullback C ⋙ TopCat.Sheaf.forget C Y ⋙ TopCat.Presheaf.stalkFunctor C y ≅
      TopCat.Sheaf.forget C X ⋙ TopCat.Presheaf.stalkFunctor C (f y) :=
  NatIso.ofComponents
    (fun F ↦ AlgebraicGeometry.PresheafedSpace.restrictStalkIso ⟨X, F.obj⟩ hf y) fun {F G} α ↦ by
      refine TopCat.Presheaf.stalk_hom_ext _ fun V hV ↦ ?_
      have hF := AlgebraicGeometry.PresheafedSpace.restrictStalkIso_hom_eq_germ ⟨X, F.obj⟩ hf V y hV
      have hG := AlgebraicGeometry.PresheafedSpace.restrictStalkIso_hom_eq_germ ⟨X, G.obj⟩ hf V y hV
      have h := TopCat.Presheaf.stalkFunctor_map_germ V y hV ((hf.sheafPullback C).map α).hom
      have h' := TopCat.Presheaf.stalkFunctor_map_germ (hf.functor.obj V) (f y) ⟨y, hV, rfl⟩ α.hom
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hG).trans ?_)))
      exact h'.symm.trans ((congrArg (· ≫ _) hF).symm.trans (Category.assoc _ _ _))

/-- `sheafPullbackCompStalkFunctorIso` sends the germ at `y` of a section over `V` to its germ at
`f y` as a section over `f '' V`. -/
@[reassoc]
theorem germ_comp_sheafPullbackCompStalkFunctorIso_hom_app (y : Y) (F : X.Sheaf C) (V : Opens Y)
    (hy : y ∈ V) :
    ((hf.sheafPullback C).obj F).presheaf.germ V y hy ≫
        (sheafPullbackCompStalkFunctorIso C hf y).hom.app F =
      F.presheaf.germ (hf.functor.obj V) (f y) ⟨y, hy, rfl⟩ :=
  AlgebraicGeometry.PresheafedSpace.restrictStalkIso_hom_eq_germ ⟨X, F.obj⟩ hf V y hy

end Stalk

section Skyscraper

variable [HasTerminal C]

open scoped Classical in
/-- The restriction along an open embedding `f` of the skyscraper sheaf at `f y` is the skyscraper
sheaf at `y`. -/
def skyscraperSheafFunctorCompSheafPullbackIso (y : Y) :
    skyscraperSheafFunctor (C := C) (f y) ⋙ hf.sheafPullback C ≅ skyscraperSheafFunctor y :=
  NatIso.ofComponents
    (fun M ↦ ObjectProperty.isoMk _
      ((hf.isOpenMap.skyscraperPresheafFunctorCompWhiskeringLeftIso hf.injective y C).app M))
    fun g ↦ by
      ext1
      exact (hf.isOpenMap.skyscraperPresheafFunctorCompWhiskeringLeftIso
        hf.injective y C).hom.naturality g

/-- The restriction along `f` of a skyscraper sheaf at a point outside the range of `f` is
terminal. -/
def isTerminalSheafPullbackSkyscraperSheaf {x : X} [∀ U : Opens X, Decidable (x ∈ U)]
    (hx : x ∉ Set.range f) (M : C) :
    IsTerminal ((hf.sheafPullback C).obj ((skyscraperSheafFunctor x).obj M)) :=
  have ht (V : (Opens Y)ᵒᵖ) :
      IsTerminal (((hf.sheafPullback C).obj ((skyscraperSheafFunctor x).obj M)).obj.obj V) :=
    isTerminalSkyscraperSheafObjObjOfNotMem (U := op (hf.functor.obj V.unop))
      fun ⟨y, _, hy⟩ ↦ hx ⟨y, hy⟩
  IsTerminal.ofUniqueHom
    (fun T ↦ ⟨{ app V := (ht V).from _, naturality _ W _ := (ht W).hom_ext _ _ }⟩)
    fun T m ↦ by ext V; exact (ht V).hom_ext _ _

end Skyscraper

section Godement

/-- Restriction of sheaves along an open embedding preserves limits. -/
instance preservesLimitsOfShape_sheafPullback (J : Type*) [Category* J] [HasLimitsOfShape J C] :
    PreservesLimitsOfShape J (hf.sheafPullback C) :=
  have : PreservesLimitsOfShape J (hf.sheafPullback C ⋙ TopCat.Sheaf.forget C Y) :=
    inferInstanceAs (PreservesLimitsOfShape J
      (TopCat.Sheaf.forget C X ⋙ (Functor.whiskeringLeft _ _ C).obj hf.functor.op))
  preservesLimitsOfShape_of_reflects_of_preserves _ (TopCat.Sheaf.forget C Y)

variable [HasColimits C] [HasProducts.{u} C]

open scoped Classical in
/-- The restriction to `Y` of the factor at `f y` of the Godement sheaf of `F` is the factor at `y`
of the Godement sheaf of the restriction of `F`. -/
def godementFactorIso (F : X.Sheaf C) (y : Y) :
    (hf.sheafPullback C).obj ((skyscraperSheafFunctor (f y)).obj (F.presheaf.stalk (f y))) ≅
      (skyscraperSheafFunctor y).obj (((hf.sheafPullback C).obj F).presheaf.stalk y) :=
  (skyscraperSheafFunctorCompSheafPullbackIso C hf y).app _ ≪≫
    (skyscraperSheafFunctor y).mapIso ((sheafPullbackCompStalkFunctorIso C hf y).app F).symm

open scoped Classical in
private theorem godementFactorIso_naturality {F G : X.Sheaf C} (α : F ⟶ G) (y : Y) :
    (hf.sheafPullback C).map ((skyscraperSheafFunctor (f y)).map
        ((TopCat.Presheaf.stalkFunctor C (f y)).map α.hom)) ≫ (godementFactorIso C hf G y).hom =
      (godementFactorIso C hf F y).hom ≫ (skyscraperSheafFunctor y).map
        ((TopCat.Presheaf.stalkFunctor C y).map ((hf.sheafPullback C).map α).hom) := by
  have h₁ := (skyscraperSheafFunctorCompSheafPullbackIso C hf y).hom.naturality
    ((TopCat.Presheaf.stalkFunctor C (f y)).map α.hom)
  have h₂ := (sheafPullbackCompStalkFunctorIso C hf y).inv.naturality α
  have h₃ := ((skyscraperSheafFunctor y).map_comp _ _).symm.trans
    ((congrArg (skyscraperSheafFunctor y).map h₂).trans ((skyscraperSheafFunctor y).map_comp _ _))
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₃).trans (Category.assoc _ _ _).symm))

open scoped Classical in
/- The coordinate at `x` of a Godement sheaf, with source written as a value of `godement`. -/
private def godementπ (X : TopCat.{u}) (F : X.Sheaf C) (x : X) :
    (godement C X).obj F ⟶ (skyscraperSheafFunctor x).obj (F.presheaf.stalk x) :=
  Pi.π (fun x ↦ (skyscraperSheafFunctor x).obj (F.presheaf.stalk x)) x

private theorem godementπ_hom_ext {G : X.Sheaf C} {F : X.Sheaf C}
    {a b : G ⟶ (godement C X).obj F} (h : ∀ x, a ≫ godementπ C X F x = b ≫ godementπ C X F x) :
    a = b :=
  Pi.hom_ext _ _ h

open scoped Classical in
private theorem godement_map_godementπ {F G : X.Sheaf C} (α : F ⟶ G) (x : X) :
    (godement C X).map α ≫ godementπ C X G x = godementπ C X F x ≫
      (skyscraperSheafFunctor x).map ((TopCat.Presheaf.stalkFunctor C x).map α.hom) :=
  godement_map_π C X α x

open scoped Classical in
private def godementObjIso (F : X.Sheaf C) :
    (hf.sheafPullback C).obj ((godement C X).obj F) ≅
      (godement C Y).obj ((hf.sheafPullback C).obj F) :=
  (PreservesProduct.iso (hf.sheafPullback C)
      fun x ↦ (skyscraperSheafFunctor x).obj (F.presheaf.stalk x)) ≪≫
    Pi.compIsoOfInjectiveOfIsTerminal
      (fun x ↦ (hf.sheafPullback C).obj ((skyscraperSheafFunctor x).obj (F.presheaf.stalk x)))
      hf.injective (fun _ hx ↦ isTerminalSheafPullbackSkyscraperSheaf C hf hx _) ≪≫
    Pi.mapIso (godementFactorIso C hf F)

open scoped Classical in
@[reassoc]
private theorem godementObjIso_hom_π (F : X.Sheaf C) (y : Y) :
    (godementObjIso C hf F).hom ≫ godementπ C Y ((hf.sheafPullback C).obj F) y =
      (hf.sheafPullback C).map (godementπ C X F (f y)) ≫ (godementFactorIso C hf F y).hom := by
  have h : ((PreservesProduct.iso (hf.sheafPullback C)
      fun x ↦ (skyscraperSheafFunctor x).obj (F.presheaf.stalk x)) ≪≫
    Pi.compIsoOfInjectiveOfIsTerminal
      (fun x ↦ (hf.sheafPullback C).obj ((skyscraperSheafFunctor x).obj (F.presheaf.stalk x)))
      hf.injective (fun _ hx ↦ isTerminalSheafPullbackSkyscraperSheaf C hf hx _) ≪≫
    Pi.mapIso (godementFactorIso C hf F)).hom ≫ Pi.π _ y =
      (hf.sheafPullback C).map (Pi.π _ (f y)) ≫ (godementFactorIso C hf F y).hom := by
    simp
  exact h

/-- **The Godement sheaf commutes with restriction along an open embedding.** -/
def godementCompSheafPullbackIso :
    godement C X ⋙ hf.sheafPullback C ≅ hf.sheafPullback C ⋙ godement C Y :=
  NatIso.ofComponents (godementObjIso C hf) fun {F G} α ↦ godementπ_hom_ext C fun y ↦ by
    simp only [Functor.comp_map, Category.assoc, godementObjIso_hom_π, godement_map_godementπ,
      godementObjIso_hom_π_assoc, ← godementFactorIso_naturality]
    simp only [← Functor.map_comp_assoc, godement_map_godementπ]

open scoped Classical in
/-- The coordinate at `y` of `godementCompSheafPullbackIso` is the restriction of the coordinate at
`f y`, up to the identification `godementFactorIso` of the factors. -/
@[reassoc]
theorem godementCompSheafPullbackIso_hom_app_π (F : X.Sheaf C) (y : Y) :
    (godementCompSheafPullbackIso C hf).hom.app F ≫ Pi.π (fun y ↦ (skyscraperSheafFunctor y).obj
        (((hf.sheafPullback C).obj F).presheaf.stalk y)) y =
      (hf.sheafPullback C).map (Pi.π (fun x ↦ (skyscraperSheafFunctor x).obj
        (F.presheaf.stalk x)) (f y)) ≫ (godementFactorIso C hf F y).hom :=
  godementObjIso_hom_π C hf F y

omit [HasColimits C] [HasProducts.{u} C] in
variable {C} in
private theorem comp_eqToHom_cancel {T A B D A' B' : C} (a : T ⟶ A) (p : A = B) (q : B = D)
    (r : D = A) (b : A ⟶ A') (c : A' ⟶ B') :
    (a ≫ eqToHom p) ≫ eqToHom q ≫ eqToHom r ≫ b ≫ c = (a ≫ b) ≫ c := by
  subst p q
  simp

open scoped Classical in
private theorem map_unit_comp_godementFactorIso_hom (F : X.Sheaf C) (y : Y) :
    (hf.sheafPullback C).map ((stalkSkyscraperSheafAdjunction (f y)).unit.app F) ≫
        (godementFactorIso C hf F y).hom =
      (stalkSkyscraperSheafAdjunction y).unit.app ((hf.sheafPullback C).obj F) := by
  ext V
  induction V with | op V => ?_
  by_cases hV : y ∈ V
  · have h₁ := stalkSkyscraperSheafAdjunction_unit_app_hom_app (f y) F
      (U := hf.functor.obj V) ⟨y, hV, rfl⟩
    have h₂ := stalkSkyscraperSheafAdjunction_unit_app_hom_app y ((hf.sheafPullback C).obj F) hV
    have h₃ := skyscraperSheafFunctor_map_hom_app_of_mem y
      ((sheafPullbackCompStalkFunctorIso C hf y).inv.app F) hV
    have h₄ := ((((sheafPullbackCompStalkFunctorIso C hf y).app F).comp_inv_eq).2
      (germ_comp_sheafPullbackCompStalkFunctorIso_hom_app C hf y F V hV).symm)
    refine Eq.trans ?_ h₂.symm
    have h₅ : ((skyscraperSheafFunctorCompSheafPullbackIso C hf y).hom.app
        (F.presheaf.stalk (f y))).hom.app (op V) = eqToHom (if_congr
          (hf.isOpenMap.apply_mem_functor_obj_iff hf.injective) rfl rfl) :=
      hf.isOpenMap.skyscraperPresheafFunctorCompWhiskeringLeftIso_hom_app_app hf.injective y _ _
    refine (congrArg₂ (· ≫ ·) h₁ (congrArg₂ (· ≫ ·) h₅ h₃)).trans ?_
    exact (comp_eqToHom_cancel _ _ _ _ _ _).trans (congrArg (· ≫ _) h₄)
  · exact (isTerminalSkyscraperSheafObjObjOfNotMem hV).hom_ext _ _

/-- `godementCompSheafPullbackIso` identifies the restriction of `F ⟶ godement C X F` with the
canonical morphism of the restriction of `F`. -/
@[reassoc (attr := simp)]
theorem map_toGodement_app_comp_godementCompSheafPullbackIso_hom_app (F : X.Sheaf C) :
    (hf.sheafPullback C).map ((toGodement C X).app F) ≫
        (godementCompSheafPullbackIso C hf).hom.app F =
      (toGodement C Y).app ((hf.sheafPullback C).obj F) := by
  classical
  refine godementπ_hom_ext C fun y ↦ ?_
  have h : (toGodement C X).app F ≫ godementπ C X F (f y) =
      (stalkSkyscraperSheafAdjunction (f y)).unit.app F := toGodement_app_π C X F (f y)
  have h' : (toGodement C Y).app ((hf.sheafPullback C).obj F) ≫ godementπ C Y _ y =
      (stalkSkyscraperSheafAdjunction y).unit.app _ := toGodement_app_π C Y _ y
  have h'' : (godementCompSheafPullbackIso C hf).hom.app F ≫ godementπ C Y _ y =
      (hf.sheafPullback C).map (godementπ C X F (f y)) ≫ (godementFactorIso C hf F y).hom :=
    godementObjIso_hom_π C hf F y
  rw [Category.assoc, h', h'', ← Functor.map_comp_assoc, h]
  exact map_unit_comp_godementFactorIso_hom C hf F y

end Godement

end TauCeti.Topology
