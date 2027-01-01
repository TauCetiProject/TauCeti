/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Compact

/-!
# Order embeddings with order-connected range

Let `j : Y ↪o α` be an order embedding of a linear order `Y`, with its order topology, into a
densely ordered conditionally complete linear order `α` such as `ℝ`. If the range of `j` is
order-connected, then `Y` is an interval of `α` up to homeomorphism
(`OrderEmbedding.isEmbedding_of_ordConnected`), and its order-connected subsets are preconnected,
as in `α` itself (`Set.OrdConnected.isPreconnected`).

Conversely, a linear order with some topology has the order topology if a strictly monotone map with
order-connected range into a linear order with the order topology induces its topology.

## Main results

* `Topology.IsInducing.orderTopology_of_ordConnected`: if a strictly monotone inducing map between
  linear orders has order-connected range and its codomain has the order topology, then so does its
  domain.
* `OrderEmbedding.isPreconnected_of_ordConnected`: an order-connected subset of `Y` is
  preconnected.
* `OrderEmbedding.mk_mem_connectedComponentIn`: two points of a vertical segment of `X × Y` lie in
  one connected component of every set that contains the segment.
* `OrderEmbedding.compactIccSpace_of_ordConnected`: the closed intervals of `Y` are compact.
-/

public section

open Set

/-- If a strictly monotone map `f : Y → α` between linear orders with order-connected range induces
the topology of `Y` from the order topology of `α`, then `Y` has the order topology. The converse is
`StrictMono.isEmbedding_of_ordConnected`. -/
theorem Topology.IsInducing.orderTopology_of_ordConnected {Y α : Type*} [LinearOrder Y]
    [TopologicalSpace Y] [LinearOrder α] [TopologicalSpace α] [OrderTopology α] {f : Y → α}
    (hf : IsInducing f) (hmono : StrictMono f) (hc : (range f).OrdConnected) : OrderTopology Y :=
  ⟨hf.eq_induced.trans (hmono.induced_topology_eq_preorder hc)⟩

/-- If an order embedding `j : Y ↪o α` into a linear order with compact closed intervals has
order-connected range, then the closed intervals of `Y` are compact. -/
theorem OrderEmbedding.compactIccSpace_of_ordConnected {Y α : Type*} [LinearOrder Y]
    [TopologicalSpace Y] [OrderTopology Y] [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
    [CompactIccSpace α] (j : Y ↪o α) (hj : (range j).OrdConnected) : CompactIccSpace Y where
  isCompact_Icc {a b} := by
    rw [(j.isEmbedding_of_ordConnected hj).isCompact_iff, OrderEmbedding.image_Icc j hj]
    exact isCompact_Icc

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

/-- Let `j : Y ↪o α` be an order embedding into a densely ordered conditionally complete linear
order with order-connected range. If a subset `S` of `X × Y` contains the vertical segment
`{x} × M` over an order-connected set `M`, then this segment lies in one connected component of
`S`. -/
theorem OrderEmbedding.mk_mem_connectedComponentIn {X : Type*} [TopologicalSpace X] (j : Y ↪o α)
    (hj : (range j).OrdConnected) {S : Set (X × Y)} {M : Set Y} (hM : M.OrdConnected) {x : X}
    {y y' : Y} (hy : y ∈ M) (hy' : y' ∈ M) (h : ∀ t ∈ M, (x, t) ∈ S) :
    (x, y') ∈ connectedComponentIn S (x, y) := by
  have hs : IsPreconnected (({x} : Set X) ×ˢ M) :=
    isPreconnected_singleton.prod (j.isPreconnected_of_ordConnected hj hM)
  refine hs.subset_connectedComponentIn (mk_mem_prod rfl hy) ?_ (mk_mem_prod rfl hy')
  rintro ⟨_, t⟩ ⟨rfl, ht⟩
  exact h t ht
