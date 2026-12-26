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
-/

public section

universe u

open CategoryTheory Limits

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

end LightProfinite
