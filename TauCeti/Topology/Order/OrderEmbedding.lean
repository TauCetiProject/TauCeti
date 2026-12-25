/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Order embeddings with order-connected range

Let `j : Y ↪o α` be an order embedding of a linear order `Y`, with its order topology, into a
densely ordered conditionally complete linear order `α` such as `ℝ`. If the range of `j` is
order-connected, then `Y` is an interval of `α` up to homeomorphism
(`OrderEmbedding.isEmbedding_of_ordConnected`), and its order-connected subsets are preconnected,
as in `α` itself (`Set.OrdConnected.isPreconnected`).

## Main results

* `OrderEmbedding.isPreconnected_of_ordConnected`: an order-connected subset of `Y` is
  preconnected.
* `OrderEmbedding.isCompact_Icc_of_ordConnected`: the closed intervals of `Y` are compact.
* `OrderEmbedding.denselyOrdered_of_ordConnected`: `Y` is densely ordered.
-/

public section

open Set

/-- If an order embedding into a densely ordered linear order has order-connected range, then its
domain is densely ordered. -/
theorem OrderEmbedding.denselyOrdered_of_ordConnected {Y α : Type*} [LinearOrder Y] [LinearOrder α]
    [DenselyOrdered α] (j : Y ↪o α) (hj : (range j).OrdConnected) : DenselyOrdered Y :=
  have := hj
  (denselyOrdered_iff_of_orderIsoClass j.orderIso).2 inferInstance

variable {Y α : Type*} [LinearOrder Y] [TopologicalSpace Y] [OrderTopology Y]
  [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α]

/-- If an order embedding `j : Y ↪o α` into a densely ordered conditionally complete linear order
has order-connected range, then every order-connected subset of `Y` is preconnected. -/
theorem OrderEmbedding.isPreconnected_of_ordConnected (j : Y ↪o α) (hj : (range j).OrdConnected)
    {M : Set Y} (hM : M.OrdConnected) : IsPreconnected M := by
  rw [← (j.isEmbedding_of_ordConnected hj).isInducing.isPreconnected_image]
  refine OrdConnected.isPreconnected ⟨?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ t ht
  obtain ⟨w, rfl⟩ := hj.out (mem_range_self x) (mem_range_self y) ht
  exact ⟨w, hM.out hx hy ⟨j.le_iff_le.1 ht.1, j.le_iff_le.1 ht.2⟩, rfl⟩

omit [DenselyOrdered α] in
/-- If an order embedding `j : Y ↪o α` into a linear order with compact closed intervals has
order-connected range, then the closed intervals of `Y` are compact. -/
theorem OrderEmbedding.isCompact_Icc_of_ordConnected [CompactIccSpace α] (j : Y ↪o α)
    (hj : (range j).OrdConnected) (a b : Y) : IsCompact (Icc a b) := by
  rw [(j.isEmbedding_of_ordConnected hj).isCompact_iff, OrderEmbedding.image_Icc j hj]
  exact isCompact_Icc
