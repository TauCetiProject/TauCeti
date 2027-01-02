/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.CompHausLike.Basic
public import TauCeti.CategoryTheory.Action.Continuous

/-!
# Compact Hausdorff spaces with a continuous action

Let `P` be a property of topological spaces and `G` a topological monoid. The objects of
`ContAction (CompHausLike P) G` are the compact Hausdorff spaces with the property `P` and a
continuous action of `G`. This file identifies `Quiver.Hom.carrierMap` with the underlying
continuous map of such spaces, so that the general results on `ContAction` apply to their points.

## Main results

* `Quiver.Hom.carrierMap_eq_hom`: for a morphism `f` of compact Hausdorff spaces with the property
  `P` and a continuous action of `G`, `f.carrierMap` is the continuous map given by the underlying
  morphism of `CompHausLike P`.
-/

public section

open CategoryTheory

universe u

variable {G : Type*} [Monoid G] [TopologicalSpace G]

-- Not a `simp` lemma: `carrierMap` is the preferred form.
/-- For a morphism `f` of compact Hausdorff spaces with a property `P` and a continuous action of
`G`, for example of profinite `G`-sets, `f.carrierMap` is the continuous map given by the underlying
morphism of `CompHausLike P`. -/
theorem Quiver.Hom.carrierMap_eq_hom {P : TopCat.{u} → Prop} {X Y : ContAction (CompHausLike P) G}
    (f : X ⟶ Y) :
    f.carrierMap = ConcreteCategory.hom f.hom.hom :=
  f.carrierMap_def
