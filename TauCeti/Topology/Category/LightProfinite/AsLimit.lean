/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.LightProfinite.AsLimit

import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Points of a light profinite set and its finite quotients

A light profinite set `S` is the sequential limit of its finite quotients `S_n`, with
projections `S.proj n` (Mathlib's `LightProfinite.asLimit`). Two points of `S` are equal as soon
as they have the same image in every `S_n`, and two points with the same image in `S_m` have the
same image in every `S_n` with `n ≤ m`.

The projection to `S_n`, as a function to the points of the finite type
`S.fintypeDiagram.obj (op n)` rather than of the light profinite set `S.component n`, is
`LightProfinite.fintypeProj`; the transition maps of `S.fintypeDiagram` commute with it
(`LightProfinite.fintypeDiagram_map_fintypeProj`).
-/

public section

universe u

open CategoryTheory Limits Opposite

namespace LightProfinite

variable {S : LightProfinite.{u}} {x y : S}

/-- The finite quotients of a light profinite set jointly separate its points. -/
lemma eq_of_forall_proj_eq (h : ∀ n, S.proj n x = S.proj n y) : x = y :=
  Concrete.isLimit_ext _ S.asLimit x y fun n ↦ h n.unop

/-- Two points with the same image in the finite quotient `S_m` have the same image in every
coarser quotient `S_n`, `n ≤ m`. -/
lemma proj_eq_of_le {n m : ℕ} (h : n ≤ m) (hxy : S.proj m x = S.proj m y) :
    S.proj n x = S.proj n y := by
  rw [← S.proj_comp_transitionMapLE' h, Function.comp_apply, Function.comp_apply, hxy]

variable (S) in
/-- The projection `S.proj n` of a light profinite set to its `n`th finite quotient, as a function
to the points of the finite type `S.fintypeDiagram.obj (op n)`. -/
@[expose] noncomputable def fintypeProj (n : ℕ) (x : S) : S.fintypeDiagram.obj (op n) := S.proj n x

variable (S) in
/-- Every point of the `n`th finite quotient lies in the image of the projection. -/
lemma fintypeProj_surjective (n : ℕ) : Function.Surjective (S.fintypeProj n) :=
  S.proj_surjective n

/-- The transition maps of `S.fintypeDiagram` commute with the projections. -/
@[simp]
lemma fintypeDiagram_map_fintypeProj {n m : ℕᵒᵖ} (f : n ⟶ m) (x : S) :
    S.fintypeDiagram.map f (S.fintypeProj n.unop x) = S.fintypeProj m.unop x :=
  congrFun (S.proj_comp_transitionMapLE' (leOfHom f.unop)) x

end LightProfinite
