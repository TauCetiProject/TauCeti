/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Continuous
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Category.TopCat.Basic

/-!
# Continuous actions as functors to `TopCat`

A monoid `G` acting on a space `X` by continuous maps `g • ·` is the same as a functor
`SingleObj G ⥤ TopCat` sending the unique object to `X`. This file defines that functor,
`TopCat.actionFunctor X G`, and records how it acts on objects and morphisms.

For a jointly continuous action, `ContAction.ofSpace` applies Mathlib's
`Action.functorCategoryEquivalence` to `TopCat.actionFunctor`. Joint continuity follows
from `Action.isContinuous_def`.
-/

public section

open CategoryTheory

universe w u v

namespace TopCat

variable (X : TopCat.{w}) (G : Type*) [Monoid G] [MulAction G X] [ContinuousConstSMul G X]

/-- A continuous action of a monoid `G` on a space `X`, as the functor `SingleObj G ⥤ TopCat`
sending the unique object to `X` and `g` to the continuous map `g • ·`. -/
@[expose]
def actionFunctor : SingleObj G ⥤ TopCat.{w} :=
  SingleObj.functor
    { toFun g := .of (ofHom ⟨(g • · : X → X), continuous_const_smul g⟩)
      map_one' := End.ext <| ConcreteCategory.hom_ext _ _ fun x ↦ one_smul G x
      map_mul' g h := End.ext <| ConcreteCategory.hom_ext _ _ fun x ↦ mul_smul g h x }

@[simp]
lemma actionFunctor_obj (Y : SingleObj G) : (X.actionFunctor G).obj Y = X :=
  (rfl)

lemma actionFunctor_map (g : G) :
    (X.actionFunctor G).map (X := SingleObj.star G) (Y := SingleObj.star G) g =
      ofHom ⟨(g • · : X → X), continuous_const_smul g⟩ :=
  (rfl)

@[simp]
lemma actionFunctor_map_apply (g : G) (x : X) :
    (X.actionFunctor G).map (X := SingleObj.star G) (Y := SingleObj.star G) g x = g • x :=
  (rfl)

end TopCat

namespace TauCeti

/-- The identity forgetful functor on topological spaces. Enable this instance locally
when using the continuous action category with `TopCat` as its ambient category. -/
@[instance_reducible, expose]
def topCatIdentityForget : HasForget₂ TopCat.{w} TopCat.{w} where
  forget₂ := 𝟭 _
  forget_comp := rfl

end TauCeti

attribute [local instance] TauCeti.topCatIdentityForget

namespace ContAction

variable (T : Type v) [Monoid T] [TopologicalSpace T]

/-- Turn an ordinary jointly continuous action into an object of the continuous action category. -/
@[expose]
def ofSpace (X : Type u) [TopologicalSpace X] [MulAction T X] [ContinuousSMul T X] :
    ContAction TopCat.{u} T where
  obj := (Action.functorCategoryEquivalence TopCat T).inverse.obj ((TopCat.of X).actionFunctor T)
  property := (Action.isContinuous_def _).mpr (continuous_smul (M := T) (X := X))

/-- Package a continuous equivariant map as a morphism between the corresponding actions. -/
def ofMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction T X] [ContinuousSMul T X] [MulAction T Y] [ContinuousSMul T Y]
    (f : C(X, Y)) (hf : ∀ t : T, ∀ x : X, f (t • x) = t • f x) :
    ofSpace T X ⟶ ofSpace T Y :=
  ⟨⟨TopCat.ofHom f, fun t ↦ by
    ext x
    exact hf t x⟩⟩

@[simp]
lemma ofSpace_obj_V (X : Type u) [TopologicalSpace X] [MulAction T X] [ContinuousSMul T X] :
    (ofSpace T X).obj.V = TopCat.of X := by rfl

@[simp]
lemma ofSpace_ρ_apply (X : Type u) [TopologicalSpace X] [MulAction T X] [ContinuousSMul T X]
    (t : T) (x : X) : ((ofSpace T X).obj.ρ t).asHom x = t • x := by rfl

@[simp]
lemma ofMap_hom_hom {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction T X] [ContinuousSMul T X] [MulAction T Y] [ContinuousSMul T Y]
    (f : C(X, Y)) (hf : ∀ t : T, ∀ x : X, f (t • x) = t • f x) :
    (ofMap T f hf).hom.hom = TopCat.ofHom f := by rfl

end ContAction
