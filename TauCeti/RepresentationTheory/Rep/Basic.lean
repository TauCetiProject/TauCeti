/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Basic

/-!
# Evaluation of composites of maps of representations

`Rep.hom_comp_apply_eq` evaluates a composite of two maps of representations at an element.
-/

public section

open CategoryTheory

universe v

/-- Evaluate a composite of maps of representations in two steps. It applies to elements that are
given in the underlying type of a concrete representation, such as morphisms `A.V ⟶ B.V` for
`Action.homRep A B`, where `rw` does not see them as elements of the representation. -/
lemma Rep.hom_comp_apply_eq {k G : Type*} [Semiring k] [Monoid G] {X Y Z : Rep.{v} k G} {φ : X ⟶ Y}
    {ψ : Y ⟶ Z} {x : X} {y : Y} {z : Z} (h : φ.hom x = y) (h' : ψ.hom y = z) :
    (φ ≫ ψ).hom x = z := by
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, h, h']
