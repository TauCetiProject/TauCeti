/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.ContinuousMap.CocompactMap

/-!
# Cocompact maps from closed subgroups

For a closed subgroup `H` of a topological group `G` and `g : G`, right multiplication
`u ↦ u g` and left multiplication `u ↦ g u` from `H` to `G` are closed embeddings, hence cocompact
maps (`Subgroup.mulRightCocompactMap`, `Subgroup.mulLeftCocompactMap`). Pulling back along them
turns compactly supported functions on `G` into compactly supported functions on `H`.
-/

public section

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

/-- Left multiplication `u ↦ g u` from a closed subgroup `H` to `G`, a closed embedding with image
`g H` and so a cocompact map. -/
def mulLeftCocompactMap (hH : IsClosed (H : Set G)) (g : G) : CocompactMap H G :=
  ⟨⟨fun u ↦ g * u, (continuous_const_mul g).comp continuous_subtypeVal⟩,
    ((Homeomorph.mulLeft g).isClosedEmbedding.comp
      hH.isClosedEmbedding_subtypeVal).tendsto_cocompact⟩

@[simp]
theorem mulLeftCocompactMap_apply (hH : IsClosed (H : Set G)) (g : G) (u : H) :
    mulLeftCocompactMap hH g u = g * u :=
  (rfl)

end Subgroup
