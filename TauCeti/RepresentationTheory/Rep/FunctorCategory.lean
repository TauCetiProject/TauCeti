/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Basic

/-!
# Representations as functors on a one-object category

A `k`-linear representation `A` of a monoid `G` is a functor `A.toFunctor` from the one-object
category `SingleObj G` to `k`-modules, sending the object to `A` and `g : G` to `A.ρ g`, and a
morphism of representations is a natural transformation between such functors. This defines the
functor `Rep.toFunctorCategory k G : Rep k G ⥤ SingleObj G ⥤ ModuleCat k`, an equivalence of
categories: up to definitional equality it is the composite of Mathlib's `Rep.RepToAction` with
the equivalence `CategoryTheory.Action.functorCategoryEquivalence`. Through it, constructions on
functors out of `SingleObj G`, such as the homology of a category with coefficients in a functor,
apply to representations.

Unlike Mathlib's composite, both definitions are reducible, so that `A.toFunctor` takes the value
`ModuleCat.of k A` and sends `g` to `ModuleCat.ofHom (A.ρ g)` up to reducible unfolding. Morphisms
between such values built from linear maps on `A` then typecheck at the transparency used by
`simp` and `rw`.

## Main definitions

* `Rep.toFunctor A`: a representation as a functor `SingleObj G ⥤ ModuleCat k`.
* `Rep.toFunctorCategory k G`: the functor `Rep k G ⥤ SingleObj G ⥤ ModuleCat k` sending `A` to
  `A.toFunctor`.

## Main results

* The instance `(Rep.toFunctorCategory k G).IsEquivalence`.
-/

public section

noncomputable section

open CategoryTheory

universe w u v

namespace Rep

variable {k : Type u} {G : Type v} [Ring k] [Monoid G]

/-- A representation `A` of `G` as the functor `SingleObj G ⥤ ModuleCat k` sending the object to
`A` and `g` to `A.ρ g`. -/
abbrev toFunctor (A : Rep.{w} k G) : SingleObj G ⥤ ModuleCat.{w} k where
  obj _ := ModuleCat.of k A
  map g := ModuleCat.ofHom (A.ρ g)
  map_id _ := by rw [SingleObj.id_as_one, map_one, Module.End.one_eq_id, ModuleCat.ofHom_id]
  map_comp _ _ := by
    rw [SingleObj.comp_as_mul, map_mul, Module.End.mul_eq_comp, ModuleCat.ofHom_comp]

variable (k G)

/-- Representations of `G` as functors `SingleObj G ⥤ ModuleCat k`: a representation `A` goes to
`A.toFunctor`, and a morphism of representations to the natural transformation whose components
are its underlying linear map. -/
abbrev toFunctorCategory : Rep.{w} k G ⥤ SingleObj G ⥤ ModuleCat.{w} k where
  obj A := A.toFunctor
  map f :=
    { app _ := ModuleCat.ofHom f.hom.toLinearMap
      naturality _ _ g := by ext; simp [hom_comm_apply] }

-- `toFunctorCategory k G` unfolds to Mathlib's composite, which is an equivalence.
instance : (toFunctorCategory.{w} k G).IsEquivalence :=
  Functor.isEquivalence_of_iso
    (F := RepToAction k G ⋙ (Action.functorCategoryEquivalence (ModuleCat.{w} k) G).functor)
    (Iso.refl _)

end Rep
