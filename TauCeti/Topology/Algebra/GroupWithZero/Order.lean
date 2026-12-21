/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.GroupWithZero.Canonical
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Order.Basic

/-!
# Order topology on the units of an ordered group with zero

When zero is the least element, the units form an interval. In particular, the ordered
subgroup criteria for discreteness apply to value groups inside the units of `ℝ≥0` with
their usual units topology.
-/

public section

/-- If `G` carries its order topology, zero is least and inversion is continuous away from
zero, then the units topology on `Gˣ` agrees with its order topology. -/
instance Units.instOrderTopology {G : Type*} [GroupWithZero G] [LinearOrder G] [IsBotZeroClass G]
    [TopologicalSpace G] [OrderTopology G] [ContinuousInv₀ G] : OrderTopology Gˣ := by
  have h : StrictMono (Units.val : Gˣ → G) := fun _ _ ↦ Units.val_lt_val.mpr
  refine ⟨Units.isEmbedding_val₀.eq_induced.trans (h.induced_topology_eq_preorder ?_)⟩
  have hr : Set.range (Units.val : Gˣ → G) = Set.Ioi 0 := by
    ext x
    simp [Set.mem_range, Units.exists_iff_ne_zero (p := (· = x)), pos_iff_ne_zero]
  rw [hr]
  infer_instance
