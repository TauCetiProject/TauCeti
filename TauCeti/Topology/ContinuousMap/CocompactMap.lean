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

Pairing a cocompact map with a continuous map gives a cocompact map, since
the first projection recovers the original map. This yields the diagonal
and the two sections of a product.

For a closed subgroup `H` of a topological group `G` and `g : G`, right multiplication
`u ↦ u g` from `H` to `G` is a closed embedding, hence a cocompact map
(`Subgroup.mulRightCocompactMap`). Pulling back along it turns compactly supported functions on `G`
into compactly supported functions on `H`.
-/

public section

namespace CocompactMap

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Pair a cocompact map with a continuous map to obtain a cocompact map into the product. -/
def prodMk (f : CocompactMap X Y) (g : C(X, Z)) : CocompactMap X (Y × Z) where
  toContinuousMap := f.toContinuousMap.prodMk g
  cocompact_tendsto' := Filter.Tendsto.of_tendsto_comp (g := Prod.fst) f.cocompact_tendsto'
    (Filter.comap_cocompact_le continuous_fst)

@[simp]
theorem prodMk_toContinuousMap (f : CocompactMap X Y) (g : C(X, Z)) :
    (f.prodMk g).toContinuousMap = f.toContinuousMap.prodMk g := by rfl

@[simp]
theorem prodMk_apply (f : CocompactMap X Y) (g : C(X, Z)) (x : X) :
    f.prodMk g x = (f x, g x) := by rfl

/-- The diagonal as a cocompact map, with first projection as a continuous left inverse. -/
def diagonal (X : Type*) [TopologicalSpace X] : CocompactMap X (X × X) :=
  (CocompactMap.id X).prodMk (.id X)

@[simp]
theorem diagonal_apply (x : X) : diagonal X x = (x, x) := by rfl

/-- Fix the second coordinate of a product to obtain a cocompact map from the first factor. -/
def prodMkLeft (b : Y) : CocompactMap X (X × Y) :=
  (CocompactMap.id X).prodMk (.const X b)

@[simp]
theorem prodMkLeft_apply (b : Y) (x : X) : prodMkLeft b x = (x, b) := by rfl

/-- Fix the first coordinate of a product to obtain a cocompact map from the second factor. -/
def prodMkRight (a : X) : CocompactMap Y (X × Y) :=
  (Homeomorph.prodComm Y X).toCocompactMap.comp (prodMkLeft a)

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
