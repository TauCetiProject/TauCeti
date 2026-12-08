/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.Homotopy.TopCat.Path
public import TauCeti.Topology.Category.TopCat.Interval

/-!
# Paths as morphisms out of `TopCat.I`

Mathlib's `TopCat.pathEquiv` identifies a path `γ` in `X : TopCat` with a morphism
`(TopCat.pathEquiv.symm γ).hom : TopCat.I ⟶ X`, which sends `t` to `γ (TopCat.I.homeomorph t)`
(`TopCat.pathEquiv_symm_hom_apply`). Along the reparametrizations `TopCat.I.firstHalf` and
`TopCat.I.secondHalf` of the two halves of the interval, the morphism of a concatenation `γ.trans δ`
restricts to the morphisms of `γ` and of `δ`, and it sends `TopCat.I.midpoint` to the point at
which they meet.

A homotopy of paths `F` from `γ` to `γ'` is a morphism `Path.Homotopy.squareHom F` to `X` from the
square `I × I`. Along the vertical side `TopCat.squareVertical s` of the square at `s` it is the
path `F.eval s`, so `γ` at `s = 0` and `γ'` at `s = 1`, and it is constant along the bottom and top
sides `TopCat.squareHorizontal 0` and `TopCat.squareHorizontal 1`.
-/

public section

open CategoryTheory

universe u

namespace TopCat

variable {X : TopCat.{u}} {x₀ x₁ x₂ : X}

/-- The morphism `TopCat.I ⟶ X` of a path `γ` sends `t` to `γ (TopCat.I.homeomorph t)`. -/
@[simp]
lemma pathEquiv_symm_hom_apply (γ : _root_.Path x₀ x₁) (t : I.{u}) :
    (pathEquiv.symm γ).hom t = γ (I.homeomorph t) :=
  (rfl)

/-- The morphism `TopCat.I ⟶ Y` of the image of a path `γ` under `g : X ⟶ Y` is the morphism of `γ`
followed by `g`. -/
@[simp]
lemma pathEquiv_symm_map_hom {Y : TopCat.{u}} (γ : _root_.Path x₀ x₁) (g : X ⟶ Y) :
    (pathEquiv.symm (γ.map g.hom.continuous)).hom = (pathEquiv.symm γ).hom ≫ g := by
  ext t
  rw [ConcreteCategory.comp_apply, pathEquiv_symm_hom_apply, pathEquiv_symm_hom_apply,
    Path.map_coe, Function.comp_apply]

/-- The concatenation of two paths passes through their common end point at the midpoint. -/
lemma pathEquiv_symm_trans_hom_midpoint (γ : _root_.Path x₀ x₁) (δ : _root_.Path x₁ x₂) :
    (pathEquiv.symm (γ.trans δ)).hom I.midpoint = x₁ := by
  rw [pathEquiv_symm_hom_apply, ← Path.extend_extends', I.coe_homeomorph_midpoint,
    Path.extend_trans_of_le_half _ _ le_rfl, mul_one_div_cancel two_ne_zero, Path.extend_one]

/-- On the first half of the interval, the concatenation of two paths is the first path. -/
lemma firstHalf_comp_pathEquiv_symm_trans_hom (γ : _root_.Path x₀ x₁) (δ : _root_.Path x₁ x₂) :
    I.firstHalf ≫ (pathEquiv.symm (γ.trans δ)).hom = (pathEquiv.symm γ).hom := by
  ext t
  rw [ConcreteCategory.comp_apply, pathEquiv_symm_hom_apply, pathEquiv_symm_hom_apply,
    ← Path.extend_extends', ← Path.extend_extends', I.coe_homeomorph_firstHalf_apply,
    Path.extend_trans_of_le_half _ _ (by linarith [(I.homeomorph t).property.2]),
    mul_div_cancel₀ _ two_ne_zero]

/-- On the second half of the interval, the concatenation of two paths is the second path. -/
lemma secondHalf_comp_pathEquiv_symm_trans_hom (γ : _root_.Path x₀ x₁) (δ : _root_.Path x₁ x₂) :
    I.secondHalf ≫ (pathEquiv.symm (γ.trans δ)).hom = (pathEquiv.symm δ).hom := by
  ext t
  rw [ConcreteCategory.comp_apply, pathEquiv_symm_hom_apply, pathEquiv_symm_hom_apply,
    ← Path.extend_extends', ← Path.extend_extends', I.coe_homeomorph_secondHalf_apply,
    Path.extend_trans_of_half_le _ _ (by linarith [(I.homeomorph t).property.1]),
    mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right]

/-- The vertical side `t ↦ (s, t)` at `s` of the square `I × I`, as a morphism from `TopCat.I`. -/
def squareVertical (s : unitInterval) : I.{u} ⟶ of (ULift.{u} (unitInterval × unitInterval)) :=
  ofHom ⟨fun t ↦ ULift.up (s, I.homeomorph t), by fun_prop⟩

-- Not `@[simp]`: `simp` does not match evaluations of morphisms into `TopCat.of _` against this
-- form, so the end point lemmas below are stated for direct use.
/-- The vertical side of the square at `s` sends `t` to `(s, t)`. -/
lemma squareVertical_apply (s : unitInterval) (t : I.{u}) :
    squareVertical s t = ULift.up (s, I.homeomorph t) :=
  (rfl)

/-- The vertical side of the square at `s` starts at `(s, 0)`. -/
lemma squareVertical_apply_zero (s : unitInterval) : squareVertical.{u} s 0 = ULift.up (s, 0) := by
  rw [squareVertical_apply, I.homeomorph_zero]

/-- The vertical side of the square at `s` ends at `(s, 1)`. -/
lemma squareVertical_apply_one (s : unitInterval) : squareVertical.{u} s 1 = ULift.up (s, 1) := by
  rw [squareVertical_apply, I.homeomorph_one]

/-- The horizontal side `s ↦ (s, t)` at `t` of the square `I × I`, a path from `(0, t)` to
`(1, t)`. -/
def squareHorizontal (t : unitInterval) :
    _root_.Path (X := ULift.{u} (unitInterval × unitInterval)) (ULift.up (0, t)) (ULift.up (1, t))
    where
  toFun s := ULift.up (s, t)
  source' := rfl
  target' := rfl

/-- The horizontal side of the square at `t` sends `s` to `(s, t)`. -/
@[simp]
lemma squareHorizontal_apply (t s : unitInterval) :
    squareHorizontal.{u} t s = ULift.up (s, t) :=
  (rfl)

end TopCat

namespace Path.Homotopy

variable {X : TopCat.{u}} {x₀ x₁ : X} {γ γ' : Path x₀ x₁}

/-- A homotopy of paths in `X : TopCat`, as a morphism to `X` from the square `I × I`. -/
def squareHom (F : γ.Homotopy γ') : TopCat.of (ULift.{u} (unitInterval × unitInterval)) ⟶ X :=
  TopCat.ofHom (F.toContinuousMap.comp ⟨ULift.down, continuous_uliftDown⟩)

/-- A homotopy of paths, as a morphism from the square, is the homotopy on its points. -/
lemma squareHom_apply (F : γ.Homotopy γ') (x : ULift.{u} (unitInterval × unitInterval)) :
    F.squareHom x = F x.down :=
  (rfl)

/-- A homotopy of paths is constant at the start point along the bottom side of the square. -/
lemma squareHom_apply_source (F : γ.Homotopy γ') (s : unitInterval) :
    F.squareHom (ULift.up (s, 0)) = x₀ :=
  F.source s

/-- A homotopy of paths is constant at the end point along the top side of the square. -/
lemma squareHom_apply_target (F : γ.Homotopy γ') (s : unitInterval) :
    F.squareHom (ULift.up (s, 1)) = x₁ :=
  F.target s

/-- Along the vertical side of the square at `s`, a homotopy of paths `F` is the path
`F.eval s`. -/
@[simp]
lemma squareVertical_comp_squareHom (F : γ.Homotopy γ') (s : unitInterval) :
    TopCat.squareVertical s ≫ F.squareHom = (TopCat.pathEquiv.symm (F.eval s)).hom :=
  (rfl)

end Path.Homotopy
