/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Functors

/-!
# Pullback of constants along a continuous map

Let `f : X ⟶ Y` be a continuous map and `A` a value, for instance an abelian group. A constant on
an open subset `U` of `Y` is also a constant on `f⁻¹ U`. This is a morphism `A_Y ⟶ f_* A_X` from the
constant sheaf on `Y` to the direct image of the constant sheaf on `X`
(`TopCat.Hom.constantSheafComap`), adjoint to the isomorphism `f⁻¹ A_Y ≅ A_X`.

## Main declarations

* `TopCat.Hom.constantSheafComap`: the morphism `A_Y ⟶ f_* A_X`.
* `TopCat.Hom.homEquiv_sheafPullbackConstantSheafIso_hom`,
  `TopCat.Hom.homEquiv_symm_constantSheafComap`: it is adjoint to `f⁻¹ A_Y ≅ A_X`.
* `TopCat.Hom.toSheafify_comp_constantSheafComap_hom`,
  `TopCat.Hom.constantSheafComap_hom_app_toSheafify_app`: it sends the constant `a` on `U` to the
  constant `a` on `f⁻¹ U`.
* `TopCat.Hom.constantSheaf_map_comp_constantSheafComap`: naturality in `A`.
* `TopCat.Hom.constantSheafComap_id`, `TopCat.Hom.constantSheafComap_comp`: functoriality in `f`.
-/

public noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe w

namespace TopCat.Hom

variable {C : Type*} [Category.{w} C] {FC : C → C → Type*} {CC : C → Type w}
  [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{w} C FC] [HasColimits C]
  [HasLimits C] [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]
  {X Y : TopCat.{w}} (f : X ⟶ Y)

/-- **Pullback of constants** along a continuous map `f : X ⟶ Y`: the morphism `A_Y ⟶ f_* A_X` from
the constant sheaf on `Y` to the direct image of the constant sheaf on `X`, sending the constant `a`
on `U` to the constant `a` on `f⁻¹ U` (`TopCat.Hom.constantSheafComap_hom_app_toSheafify_app`). It
is adjoint to the isomorphism `f⁻¹ A_Y ≅ A_X`. -/
def constantSheafComap (A : C) :
    (constantSheaf (Opens.grothendieckTopology Y) C).obj A ⟶
      (Sheaf.pushforward C f).obj ((constantSheaf (Opens.grothendieckTopology X) C).obj A) :=
  (Sheaf.pullbackPushforwardAdjunction C f).homEquiv _ _
    ((Opens.map f).sheafPullbackConstantSheafIso C
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) A).hom

/-- The adjoint of the isomorphism `f⁻¹ A_Y ≅ A_X` is `TopCat.Hom.constantSheafComap`. Not
`@[simp]`: `CategoryTheory.Functor.sheafPullbackConstantSheafIso_hom` rewrites the left-hand side
first. -/
theorem homEquiv_sheafPullbackConstantSheafIso_hom (A : C) :
    (Sheaf.pullbackPushforwardAdjunction C f).homEquiv _ _
      ((Opens.map f).sheafPullbackConstantSheafIso C
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) A).hom =
      f.constantSheafComap A :=
  (rfl)

/-- The adjoint of `TopCat.Hom.constantSheafComap` is the isomorphism `f⁻¹ A_Y ≅ A_X`. -/
@[simp]
theorem homEquiv_symm_constantSheafComap (A : C) :
    ((Sheaf.pullbackPushforwardAdjunction C f).homEquiv _ _).symm (f.constantSheafComap A) =
      ((Opens.map f).sheafPullbackConstantSheafIso C
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) A).hom :=
  (Equiv.symm_apply_eq _).2 (f.homEquiv_sheafPullbackConstantSheafIso_hom A).symm

/-- On the constant presheaves, `TopCat.Hom.constantSheafComap` is the identity of `A`. -/
@[reassoc (attr := simp)]
theorem toSheafify_comp_constantSheafComap_hom (A : C) :
    toSheafify (Opens.grothendieckTopology Y) ((Functor.const _).obj A) ≫
        (f.constantSheafComap A).hom =
      Functor.whiskerLeft (Opens.map f).op
        (toSheafify (Opens.grothendieckTopology X) ((Functor.const _).obj A)) := by
  have h := Functor.homEquiv_sheafPullbackConstantSheafHom (Opens.map f) C
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) A
  rw [Adjunction.comp_homEquiv, Equiv.trans_apply, Adjunction.homEquiv_unit,
    sheafificationAdjunction_unit_app] at h
  rw [constantSheafComap, Functor.sheafPullbackConstantSheafIso_hom]
  -- `TopCat.Sheaf.pullbackPushforwardAdjunction` is `Functor.sheafAdjunctionContinuous` for
  -- `Opens.map f`, and the constant sheaf is the sheafification of the constant presheaf, both by
  -- definition.
  exact h

/-- `TopCat.Hom.constantSheafComap` sends the constant `a` on `U` to the constant `a` on `f⁻¹ U`.
Not `@[simp]`: `simp` rewrites the sections of the direct image in the type of the left-hand side
first. -/
theorem constantSheafComap_hom_app_toSheafify_app (A : C) (U : Opens Y) (a : ToType A) :
    (f.constantSheafComap A).hom.app (op U)
        ((toSheafify (Opens.grothendieckTopology Y) ((Functor.const _).obj A)).app (op U) a) =
      (toSheafify (Opens.grothendieckTopology X) ((Functor.const _).obj A)).app
        (op ((Opens.map f).obj U)) a := by
  rw [← ConcreteCategory.comp_apply]
  exact congr($(NatTrans.congr_app (f.toSheafify_comp_constantSheafComap_hom A) (op U)) a)

/-- Pullback of constants is natural in the value. -/
@[reassoc]
theorem constantSheaf_map_comp_constantSheafComap {A B : C} (g : A ⟶ B) :
    (constantSheaf (Opens.grothendieckTopology Y) C).map g ≫ f.constantSheafComap B =
      f.constantSheafComap A ≫ (Sheaf.pushforward C f).map
        ((constantSheaf (Opens.grothendieckTopology X) C).map g) := by
  rw [constantSheafComap, constantSheafComap, Functor.sheafPullbackConstantSheafIso_hom,
    Functor.sheafPullbackConstantSheafIso_hom]
  exact (Sheaf.pullbackPushforwardAdjunction C f).homEquiv_naturality_left_square _ _ _ _
    (Functor.sheafPullbackConstantSheafHom_naturality (Opens.map f) C
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) g)

/-- **Functoriality of the pullback of constants: the identity.** The direct image along `𝟙 X` of a
sheaf is the sheaf itself, by definition (`TopCat.Sheaf.pushforward_obj_of_eq_id`), so the identity
of the constant sheaf is also a morphism to it. -/
@[simp]
theorem constantSheafComap_id (A : C) :
    (𝟙 X : X ⟶ X).constantSheafComap A =
      𝟙 ((constantSheaf (Opens.grothendieckTopology X) C).obj A) := by
  refine constantSheaf_hom_ext _ ?_
  -- Whiskering with `Opens.map (𝟙 X)` is the identity, by definition.
  exact (toSheafify_comp_constantSheafComap_hom (𝟙 X) A).trans (Category.comp_id _).symm

/-- **Functoriality of the pullback of constants: composition.** Pulling constants back along
`g : Y ⟶ Z` and then along `f : X ⟶ Y` is pulling them back along `f ≫ g`. The direct image
`(f ≫ g)_* A_X` is `g_* f_* A_X` by definition (`TopCat.Sheaf.pushforward_obj_of_eq_comp`). -/
theorem constantSheafComap_comp {Z : TopCat.{w}} (g : Y ⟶ Z) (A : C) :
    (f ≫ g).constantSheafComap A =
      g.constantSheafComap A ≫ (Sheaf.pushforward C g).map (f.constantSheafComap A) := by
  refine constantSheaf_hom_ext _ <|
    (toSheafify_comp_constantSheafComap_hom (f ≫ g) A).trans (Eq.trans ?_
      (g.toSheafify_comp_constantSheafComap_hom_assoc A _).symm)
  -- The direct image along `g` of a morphism is its whiskering with `Opens.map g`
  -- (`TopCat.Sheaf.pushforward_map`), and whiskering with `Opens.map (f ≫ g)` is whiskering with
  -- `Opens.map f` and then with `Opens.map g`, both by definition.
  exact congrArg (Functor.whiskerLeft (Opens.map g).op)
    (f.toSheafify_comp_constantSheafComap_hom A).symm

end TopCat.Hom
