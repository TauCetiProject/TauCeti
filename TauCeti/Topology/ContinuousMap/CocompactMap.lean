/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.ContinuousMap.CocompactMap

/-!
# Cocompact continuous maps

Constructions of `CocompactMap`s:

* `ContinuousMap.toCocompactMapOfCompactSpace`: every continuous map out of a compact space is
  cocompact.
* `Subgroup.mulRightCocompactMap`: for a closed subgroup `H` of a topological group `G` and `g : G`,
  right multiplication `u ↦ u g` from `H` to `G` is a closed embedding, hence a cocompact map.
  Pulling back along it turns compactly supported functions on `G` into compactly supported
  functions on `H`.
-/

public section

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every continuous map out of a compact space is cocompact. -/
def toCocompactMapOfCompactSpace [CompactSpace X] (f : C(X, Y)) : CocompactMap X Y :=
  ⟨f, Filter.cocompact_eq_bot (X := X) ▸ Filter.tendsto_bot⟩

/-- `ContinuousMap.toCocompactMapOfCompactSpace` has the same underlying function as `f`. -/
@[simp]
theorem toCocompactMapOfCompactSpace_apply [CompactSpace X] (f : C(X, Y)) (x : X) :
    f.toCocompactMapOfCompactSpace x = f x :=
  (rfl)

end ContinuousMap

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] {H : Subgroup G}

/-- Right multiplication `u ↦ u g` from a closed subgroup `H` to `G`, a closed embedding and so a
cocompact map. -/
def mulRightCocompactMap (hH : IsClosed (H : Set G)) (g : G) : CocompactMap H G :=
  ⟨⟨fun u ↦ (u : G) * g, (continuous_mul_const g).comp continuous_subtypeVal⟩,
    ((Homeomorph.mulRight g).isClosedEmbedding.comp
      hH.isClosedEmbedding_subtypeVal).tendsto_cocompact⟩

@[simp]
theorem mulRightCocompactMap_apply (hH : IsClosed (H : Set G)) (g : G) (u : H) :
    mulRightCocompactMap hH g u = u * g :=
  (rfl)

end Subgroup
