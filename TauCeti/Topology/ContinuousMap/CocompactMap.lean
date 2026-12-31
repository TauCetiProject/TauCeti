/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.ContinuousMap.CocompactMap

/-!
# Cocompact maps into products and from closed subgroups

The diagonal and the two sections of a product are cocompact because they
have continuous left inverses given by coordinate projections.

For a closed subgroup `H` of a topological group `G` and `g : G`, right multiplication
`u ↦ u g` from `H` to `G` is a closed embedding, hence a cocompact map
(`Subgroup.mulRightCocompactMap`). Pulling back along it turns compactly supported functions on `G`
into compactly supported functions on `H`.
-/

public section

namespace CocompactMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The diagonal as a cocompact map, with first projection as a continuous left inverse. -/
def diagonal (X : Type*) [TopologicalSpace X] : CocompactMap X (X × X) where
  toContinuousMap := (ContinuousMap.id X).prodMk (.id X)
  cocompact_tendsto' := Filter.Tendsto.of_tendsto_comp (g := Prod.fst) Filter.tendsto_id
    (Filter.comap_cocompact_le continuous_fst)

@[simp]
theorem diagonal_apply (x : X) : diagonal X x = (x, x) := by rfl

/-- Fix the second coordinate of a product to obtain a cocompact map from the first factor. -/
def prodMkLeft (b : Y) : CocompactMap X (X × Y) where
  toContinuousMap := (ContinuousMap.id X).prodMk (.const X b)
  cocompact_tendsto' := Filter.Tendsto.of_tendsto_comp (g := Prod.fst) Filter.tendsto_id
    (Filter.comap_cocompact_le continuous_fst)

@[simp]
theorem prodMkLeft_apply (b : Y) (x : X) : prodMkLeft b x = (x, b) := by rfl

/-- Fix the first coordinate of a product to obtain a cocompact map from the second factor. -/
def prodMkRight (a : X) : CocompactMap Y (X × Y) where
  toContinuousMap := (ContinuousMap.const Y a).prodMk (.id Y)
  cocompact_tendsto' := Filter.Tendsto.of_tendsto_comp (g := Prod.snd) Filter.tendsto_id
    (Filter.comap_cocompact_le continuous_snd)

@[simp]
theorem prodMkRight_apply (a : X) (y : Y) : prodMkRight a y = (a, y) := by rfl

end CocompactMap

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
