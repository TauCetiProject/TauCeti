/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.Topology.Category.Profinite.Basic
public import TauCeti.CategoryTheory.Action.Continuous

/-!
# Fibre products of profinite sets with a continuous action

For a topological monoid `G`, the category `ContAction Profinite G` consists of the profinite sets
with a continuous action of `G`. It has pullbacks, because continuous actions are closed under
limits in `Action Profinite G`. This file describes the points of these pullbacks.

## Main definitions

* `ContAction.carrierMap`: the continuous map underlying a morphism.

## Main results

* `ContAction.existsUnique_of_isPullback`: the points of a pullback of `f : X ⟶ Z` and
  `g : Y ⟶ Z` are the pairs of points of `X` and `Y` with the same image in `Z`.

## References

* P. Scholze, *p-adic Hodge theory for rigid-analytic varieties*, §3.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v u

-- Mathlib proves this for the abbreviation `Profinite.toTopCat`. Instance search does not identify
-- it with `forget₂ Profinite TopCat`, which is the functor in the definition of `ContAction`.
/-- The forgetful functor from profinite sets to topological spaces preserves small limits. -/
instance Profinite.preservesLimits_forget₂_topCat :
    PreservesLimits (forget₂ Profinite.{u} TopCat.{u}) :=
  inferInstanceAs (PreservesLimits Profinite.toTopCat)

namespace ContAction

variable {G : Type v} [Monoid G] [TopologicalSpace G]

/-- Profinite `G`-sets have fibre products. -/
example : HasPullbacks (ContAction Profinite.{u} G) := inferInstance

-- An abbreviation, so that the lemmas on `ConcreteCategory.hom` and on continuous maps apply.
/-- The continuous map underlying a morphism of profinite `G`-sets. -/
abbrev carrierMap {X Y : ContAction Profinite.{u} G} (f : X ⟶ Y) : C(X.obj.V, Y.obj.V) :=
  ConcreteCategory.hom f.hom.hom

/-- Fibre products of profinite `G`-sets are computed on underlying sets: for a pullback `P` of
`f : X ⟶ Z` and `g : Y ⟶ Z`, each pair of points of `X` and `Y` with the same image in `Z` comes
from exactly one point of `P`. -/
theorem existsUnique_of_isPullback {P X Y Z : ContAction Profinite.{u} G} {p : P ⟶ X} {q : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback p q f g) {x : X.obj.V} {y : Y.obj.V}
    (hxy : carrierMap f x = carrierMap g y) : ∃! z, carrierMap p z = x ∧ carrierMap q z = y := by
  have h' := h.map (ObjectProperty.ι _ ⋙ Action.forget Profinite.{u} G ⋙ forget Profinite.{u})
  obtain ⟨z, hz⟩ := Types.exists_of_isPullback h' x y hxy
  exact ⟨z, hz, fun z' hz' ↦ Types.ext_of_isPullback h' (hz'.1.trans hz.1.symm)
    (hz'.2.trans hz.2.symm)⟩

end ContAction
