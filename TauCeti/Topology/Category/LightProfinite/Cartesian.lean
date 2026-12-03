/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.LightProfinite.Cartesian

/-!
# Evaluation in the cartesian monoidal structure on light profinite sets

Left whiskering acts on the second coordinate of the type-theoretic product.

A point of `X ⊗ Y` is a pair of coordinates. `LightProfinite.prodMk` builds such a point with the
type `X ⊗ Y` rather than `X × Y`, so that equations between points of products can be rewritten
without unfolding the cartesian monoidal structure.
-/

public section

universe u

open CategoryTheory MonoidalCategory

namespace LightProfinite

/-- Left whiskering applies the given morphism to the second coordinate. -/
lemma whiskerLeft_apply (S : LightProfinite.{u}) {T U : LightProfinite.{u}}
    (f : T ⟶ U) (x : S) (y : T) : (S ◁ f) (x, y) = (x, f y) := by
  rfl

variable {X Y Z : LightProfinite.{u}}

/-- The point of the product `X ⊗ Y` with coordinates `x` and `y`. -/
def prodMk (x : X) (y : Y) : (X ⊗ Y : LightProfinite.{u}) := (x, y)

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

@[simp]
lemma whiskerLeft_prodMk (g : Y ⟶ Z) (x : X) (y : Y) :
    (X ◁ g) (prodMk x y) = prodMk x (g y) := by
  rfl

@[simp]
lemma whiskerRight_prodMk (f : X ⟶ Z) (x : X) (y : Y) :
    (f ▷ Y) (prodMk x y) = prodMk (f x) y := by
  rfl

end LightProfinite
