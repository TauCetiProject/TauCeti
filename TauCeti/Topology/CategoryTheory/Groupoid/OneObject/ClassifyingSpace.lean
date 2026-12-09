/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CategoryTheory.Groupoid.Examples
public import TauCeti.Topology.CategoryTheory.ThinClassifyingSpace
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# The classifying space of a one-object category

A continuous monoid homomorphism induces a map between the thin classifying spaces of
the corresponding one-object categories.

## Main results

* `ContinuousMonoidHom.thinClassifyingSpaceMap` is the induced map.
* `ContinuousMonoidHom.thinClassifyingSpaceMap_ι` describes its action on simplices.
* `ContinuousMonoidHom.thinClassifyingSpaceMap_id` and
  `ContinuousMonoidHom.thinClassifyingSpaceMap_comp` give the functoriality laws.
-/

public noncomputable section

open CategoryTheory CategoryTheory.SimplicialObject
open scoped Simplicial

universe u

namespace ContinuousMonoidHom

variable {M N P : Type u} [Monoid M] [Monoid N] [Monoid P]
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

/-- The map on the topological bar bases induced by a continuous monoid homomorphism. -/
def thinClassifyingSpaceMap (f : M →ₜ* N) : TauCeti.thinClassifyingSpace (SingleObj M) ⟶
    TauCeti.thinClassifyingSpace (SingleObj N) :=
  TauCeti.thinClassifyingSpaceMap f.toMonoidHom.toFunctor (by
    apply (TauCeti.OneObjectGroupoid.continuous_mapTotal_iff N _).mpr
    simpa only [Function.comp_def, TauCeti.OneObjectGroupoid.arrowHomeomorph_apply,
      Functor.toPrefunctor_map, SingleObj.mapHom_apply_map] using!
      f.continuous.comp (TauCeti.OneObjectGroupoid.arrowHomeomorph M).continuous)

@[simp] theorem thinClassifyingSpaceMap_ι (f : M →ₜ* N) (n : ℕ)
    (F : ComposableArrows (SingleObj M) n) (t : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    f.thinClassifyingSpaceMap
      (geometricRealization.ι (TauCeti.topologicalNerve (SingleObj M)) n (F, t)) =
      geometricRealization.ι (TauCeti.topologicalNerve (SingleObj N)) n
        ((f.toMonoidHom.toFunctor.mapComposableArrows n).obj F, t) :=
  TauCeti.thinClassifyingSpaceMap_ι _ _ n F t

@[simp] theorem thinClassifyingSpaceMap_id :
    (ContinuousMonoidHom.id M).thinClassifyingSpaceMap =
      𝟙 (TauCeti.thinClassifyingSpace (SingleObj M)) :=
  TauCeti.thinClassifyingSpaceMap_id (SingleObj M)

theorem thinClassifyingSpaceMap_comp (f : M →ₜ* N) (g : N →ₜ* P) :
    (g.comp f).thinClassifyingSpaceMap = f.thinClassifyingSpaceMap ≫ g.thinClassifyingSpaceMap :=
  TauCeti.thinClassifyingSpaceMap_comp f.toMonoidHom.toFunctor g.toMonoidHom.toFunctor _ _

end ContinuousMonoidHom
