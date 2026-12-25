/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Set.OrdConnectedComponent
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.T5

/-!
# Order-connected components of open sets

Let `U` be an open set in a linear order with the order topology. Its order-connected components
`Set.ordConnectedComponent U x` are open. They partition `U`, so a compact subset of `U` meets only
finitely many of them, and meets each of them in a compact set.

## Main results

* `IsOpen.ordConnectedComponent`: the order-connected components of an open set are open.
* `IsCompact.finite_image_ordConnectedComponent`: a compact subset of an open set meets finitely
  many of its order-connected components.
* `IsCompact.inter_ordConnectedComponent`: a compact subset of an open set meets each of its
  order-connected components in a compact set.
-/

public section

open Set Topology

variable {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α] {K U : Set α}

/-- The order-connected components of an open set are open. -/
theorem IsOpen.ordConnectedComponent (hU : IsOpen U) (x : α) :
    IsOpen (U.ordConnectedComponent x) := by
  refine isOpen_iff_mem_nhds.2 fun y hy ↦ ?_
  rw [ordConnectedComponent_eq hy]
  exact ordConnectedComponent_mem_nhds.2 (hU.mem_nhds (ordConnectedComponent_subset hy))

/-- A compact subset of an open set meets finitely many of its order-connected components. -/
theorem IsCompact.finite_image_ordConnectedComponent (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) : (U.ordConnectedComponent '' K).Finite := by
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover U.ordConnectedComponent fun x hx ↦
    ordConnectedComponent_mem_nhds.2 (hU.mem_nhds (hKU hx))
  refine (t.finite_toSet.image U.ordConnectedComponent).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (ht hy)
  exact ⟨x, hx, ordConnectedComponent_eq hxy⟩

/-- A compact subset of an open set meets each of its order-connected components in a compact
set. -/
theorem IsCompact.inter_ordConnectedComponent (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (x : α) : IsCompact (K ∩ U.ordConnectedComponent x) := by
  have h : K ∩ U.ordConnectedComponent x =
      K \ ⋃ y ∈ K \ U.ordConnectedComponent x, U.ordConnectedComponent y := by
    ext z
    refine ⟨fun ⟨hz, hzx⟩ ↦ ⟨hz, fun hz' ↦ ?_⟩, fun ⟨hz, hz'⟩ ↦ ⟨hz, ?_⟩⟩
    · obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hz'
      exact hy.2 (mem_ordConnectedComponent_trans hzx (mem_ordConnectedComponent_comm.1 hzy))
    · by_contra hzx
      exact hz' (mem_iUnion₂.2 ⟨z, ⟨hz, hzx⟩, self_mem_ordConnectedComponent.2 (hKU hz)⟩)
  rw [h]
  exact hK.diff (isOpen_biUnion fun y _ ↦ hU.ordConnectedComponent y)
