/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.Algebra.Homology.DerivedCategory.Functoriality
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.Topology.Sheaves.Stalks.ConstantSheaf
public import TauCeti.Topology.Sheaves.Stalks.Pullback

/-!
# Inverse images on derived categories of sheaves

Let `A` be an abelian category such as the category of modules over a ring, with the assumptions
under which `TauCeti.Topology.Sheaves.Functors` treats inverse images of sheaves. Inverse images,
constant sheaves and stalks are exact functors on sheaves with values in `A`, so they act on the
derived categories termwise, by
`CategoryTheory.Functor.mapDerivedCategory`. This file names the inverse image functor on derived
categories and gives its comparisons with identities, composites, stalks and constant sheaves as
natural isomorphisms.

## Main declarations

* `TopCat.Sheaf.derivedPullback`: the inverse image functor on derived categories.
* `TopCat.Sheaf.derivedPullbackIdIso`, `TopCat.Sheaf.derivedPullbackCompIsoOfEq`: the inverse image
  along the identity is the identity, and inverse images compose.
* `TopCat.Sheaf.derivedPullbackCompStalkIso`: the stalk of `f^* K` at `y` is the stalk of `K` at
  `f y`.
* `TopCat.Sheaf.constantSheafCompDerivedPullbackIso`: inverse images of constant complexes are
  constant.
* `TopCat.Sheaf.constantSheafCompDerivedStalkIso`: the stalks of a constant complex are its value.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace

universe w₁ w₂ w₃ w₄ u

namespace TopCat.Sheaf

variable (A : Type*) [Category.{u} A] [Abelian A] {FA : A → A → Type*} {CA : A → Type u}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [HasColimits A]
  [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms] {X Y T : TopCat.{u}}
  [HasDerivedCategory.{w₁} (X.Sheaf A)]
  [HasDerivedCategory.{w₂} (Y.Sheaf A)]
  [HasDerivedCategory.{w₃} (T.Sheaf A)]

/-- The inverse image functor on the derived categories of sheaves along a continuous map: the
inverse image of sheaves is exact, so it acts termwise. -/
-- an abbreviation, so that the lemmas on `Functor.mapDerivedCategory` apply to it
abbrev derivedPullback (f : Y ⟶ X) :
    DerivedCategory (X.Sheaf A) ⥤ DerivedCategory (Y.Sheaf A) :=
  (TopCat.Sheaf.pullback A f).mapDerivedCategory

variable (X) in
/-- On derived categories, the inverse image along the identity is the identity. -/
def derivedPullbackIdIso : derivedPullback A (𝟙 X) ≅ 𝟭 _ :=
  NatIso.mapDerivedCategoryToId (pullbackIdIso A X)

variable (X) in
/-- `derivedPullbackIdIso` is induced by the isomorphism `pullbackIdIso` on sheaves. -/
theorem derivedPullbackIdIso_hom :
    (derivedPullbackIdIso A X).hom =
      NatTrans.mapDerivedCategory (pullbackIdIso A X).hom ≫
        (Functor.mapDerivedCategoryIdIso _).hom := by
  rw [derivedPullbackIdIso, NatIso.mapDerivedCategoryToId_hom]

/-- On derived categories, inverse images compose: for `g ≫ f = h`, the inverse image along `f`
followed by the inverse image along `g` is the inverse image along `h`. -/
def derivedPullbackCompIsoOfEq {g : T ⟶ Y} {f : Y ⟶ X} {h : T ⟶ X} (hgf : g ≫ f = h) :
    derivedPullback A f ⋙ derivedPullback A g ≅ derivedPullback A h :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫
    NatIso.mapDerivedCategory (pullbackCompIsoOfEq A hgf)

/-- `derivedPullbackCompIsoOfEq` is the comparison of derived functors of composites, followed by
the derived isomorphism `pullbackCompIsoOfEq` of inverse images of sheaves. -/
theorem derivedPullbackCompIsoOfEq_hom {g : T ⟶ Y} {f : Y ⟶ X} {h : T ⟶ X} (hgf : g ≫ f = h) :
    (derivedPullbackCompIsoOfEq A hgf).hom =
      (Functor.mapDerivedCategoryCompIso _ _).hom ≫
        NatTrans.mapDerivedCategory (pullbackCompIsoOfEq A hgf).hom := by
  rw [derivedPullbackCompIsoOfEq, Iso.trans_hom, NatIso.mapDerivedCategory_hom]

variable [HasDerivedCategory.{w₄} A]

/-- On derived categories, the stalk of `f^* K` at `y` is the stalk of `K` at `f y`. -/
def derivedPullbackCompStalkIso (f : Y ⟶ X) (y : Y) :
    derivedPullback A f ⋙ (forget A Y ⋙
        Presheaf.stalkFunctor A y).mapDerivedCategory ≅
      (forget A X ⋙
        Presheaf.stalkFunctor A (f y)).mapDerivedCategory :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫
    NatIso.mapDerivedCategory (pullbackCompStalkFunctorIso A f y)

/-- `derivedPullbackCompStalkIso` is the comparison of derived functors of composites, followed by
the derived isomorphism `pullbackCompStalkFunctorIso` of stalks of sheaves. -/
theorem derivedPullbackCompStalkIso_hom (f : Y ⟶ X) (y : Y) :
    (derivedPullbackCompStalkIso A f y).hom =
      (Functor.mapDerivedCategoryCompIso _ _).hom ≫ NatTrans.mapDerivedCategory
        (pullbackCompStalkFunctorIso A f y).hom := by
  rw [derivedPullbackCompStalkIso, Iso.trans_hom, NatIso.mapDerivedCategory_hom]

/-- On derived categories, the inverse image of a constant complex is the constant complex with the
same value. -/
def constantSheafCompDerivedPullbackIso (f : Y ⟶ X) :
    (constantSheaf (Opens.grothendieckTopology X) A).mapDerivedCategory ⋙
        derivedPullback A f ≅
      (constantSheaf (Opens.grothendieckTopology Y) A).mapDerivedCategory :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫ NatIso.mapDerivedCategory
    -- `TopCat.Sheaf.pullback _ f` is by definition the sheaf pullback along `Opens.map f`.
    ((Opens.map f).constantSheafCompSheafPullbackIso A _ _)

/-- `constantSheafCompDerivedPullbackIso` is the comparison of derived functors of composites,
followed by the derived isomorphism of inverse images of constant sheaves. -/
theorem constantSheafCompDerivedPullbackIso_hom (f : Y ⟶ X) :
    (constantSheafCompDerivedPullbackIso A f).hom =
      (Functor.mapDerivedCategoryCompIso _ (TopCat.Sheaf.pullback A f)).hom ≫
        NatTrans.mapDerivedCategory ((Opens.map f).constantSheafCompSheafPullbackIso
          A (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).hom := by
  rw [constantSheafCompDerivedPullbackIso, Iso.trans_hom]
  -- `rw` does not see through `TopCat.Sheaf.pullback _ f`, the sheaf pullback along `Opens.map f`
  exact congrArg (_ ≫ ·) (NatIso.mapDerivedCategory_hom _)

/-- On derived categories, the stalk at `x` of the constant complex with value `P` is `P`. -/
def constantSheafCompDerivedStalkIso (x : X) :
    (constantSheaf (Opens.grothendieckTopology X) A).mapDerivedCategory ⋙
      (forget A X ⋙
        Presheaf.stalkFunctor A x).mapDerivedCategory ≅ 𝟭 _ :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫
    NatIso.mapDerivedCategoryToId (constantSheafCompStalkFunctorIso x)

/-- `constantSheafCompDerivedStalkIso` is the comparison of derived functors of composites, followed
by the isomorphism with the identity that `constantSheafCompStalkFunctorIso` induces. -/
theorem constantSheafCompDerivedStalkIso_hom (x : X) :
    (constantSheafCompDerivedStalkIso A x).hom =
      (Functor.mapDerivedCategoryCompIso _ _).hom ≫
        (NatIso.mapDerivedCategoryToId (constantSheafCompStalkFunctorIso x)).hom := by
  rw [constantSheafCompDerivedStalkIso, Iso.trans_hom]

end TopCat.Sheaf
