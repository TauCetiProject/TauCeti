/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.CompHausLike.ContAction
public import TauCeti.Topology.Category.Profinite.Basic

/-!
# Profinite sets with a continuous action

For a topological monoid `G`, the category `ContAction Profinite G` consists of the profinite sets
with a continuous action of `G`. It has all small limits, in particular fibre products, and fibre
products are computed on underlying sets. Both facts are instances of the general results in
`TauCeti.CategoryTheory.Action.Continuous`. The examples of this file state them for
profinite sets.

## References

* P. Scholze, *p-adic Hodge theory for rigid-analytic varieties*, §3.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

variable {G : Type*} [Monoid G] [TopologicalSpace G]

/-- Profinite `G`-sets have all small limits. -/
example : HasLimits (ContAction Profinite.{u} G) := inferInstance

/-- Profinite `G`-sets have fibre products. -/
example : HasPullbacks (ContAction Profinite.{u} G) := inferInstance

/-- Fibre products of profinite `G`-sets are computed on underlying sets. -/
example {P X Y Z : ContAction Profinite.{u} G} {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback p q f g) {x : X.obj.V} {y : Y.obj.V} (hxy : f.hom.hom x = g.hom.hom y) :
    ∃! z : P.obj.V, p.hom.hom z = x ∧ q.hom.hom z = y := by
  have hz := h.existsUnique_carrierMap (x := x) (y := y)
    (by simpa only [Quiver.Hom.carrierMap_eq_hom] using hxy)
  simp only [Quiver.Hom.carrierMap_eq_hom] at hz
  exact hz
