/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.LightProfinite.Cartesian

/-!
# Evaluation in the cartesian monoidal structure on light profinite sets

A point of `X ⊗ Y` is a pair of coordinates. `LightProfinite.prodMk` builds such a point with the
type `X ⊗ Y` rather than `X × Y`, so that equations between points of products can be rewritten
without unfolding the cartesian monoidal structure. Whiskering acts on the corresponding
coordinate of such a point.
-/

public section

universe u

open CategoryTheory MonoidalCategory

namespace LightProfinite

variable {X Y Z : LightProfinite.{u}}

/-- The point of the product `X ⊗ Y` with coordinates `x` and `y`. -/
@[expose] def prodMk (x : X) (y : Y) : (X ⊗ Y : LightProfinite.{u}) := (x, y)

/-- Every point of a product of light profinite sets is a pair of coordinates. -/
@[elab_as_elim]
lemma prodMk_induction {P : (X ⊗ Y : LightProfinite.{u}) → Prop} (h : ∀ x y, P (prodMk x y))
    (p : (X ⊗ Y : LightProfinite.{u})) : P p :=
  h p.1 p.2

@[simp]
lemma fst_prodMk (x : X) (y : Y) : CartesianMonoidalCategory.fst X Y (prodMk x y) = x := by
  rfl

@[simp]
lemma snd_prodMk (x : X) (y : Y) : CartesianMonoidalCategory.snd X Y (prodMk x y) = y := by
  rfl

@[simp]
protected lemma lift_apply {W : LightProfinite.{u}} (f : W ⟶ X) (g : W ⟶ Y) (w : W) :
    CartesianMonoidalCategory.lift f g w = prodMk (f w) (g w) := by
  rfl

/-- Left whiskering applies the given morphism to the second coordinate. -/
@[simp]
lemma whiskerLeft_prodMk (g : Y ⟶ Z) (x : X) (y : Y) :
    (X ◁ g) (prodMk x y) = prodMk x (g y) := by
  rfl

/-- Right whiskering applies the given morphism to the first coordinate. -/
@[simp]
lemma whiskerRight_prodMk (f : X ⟶ Z) (x : X) (y : Y) :
    (f ▷ Y) (prodMk x y) = prodMk (f x) y := by
  rfl

/-- Morphisms out of a triple product of light profinite sets agree if they agree at every
point. -/
lemma hom_ext₃ {A B C W : LightProfinite.{u}} {f g : A ⊗ (B ⊗ C) ⟶ W}
    (h : ∀ a b c, f (prodMk a (prodMk b c)) = g (prodMk a (prodMk b c))) : f = g := by
  refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  induction p using prodMk_induction with | h a p
  induction p using prodMk_induction with | h b c
  exact h a b c

end LightProfinite
