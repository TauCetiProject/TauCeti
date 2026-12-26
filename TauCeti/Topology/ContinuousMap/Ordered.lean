/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.Order.OrderClosed

/-!
# The pointwise order on `C(X, Y)` is closed

If the order on `Y` is closed, then so is the pointwise order on the space `C(X, Y)` of continuous
maps with the compact-open topology: `f ≤ g` is an intersection over the points `a` of the closed
conditions `f a ≤ g a`, and evaluation at a point is continuous. In particular limits of
nonnegative functions are nonnegative, and closed order intervals of `C(X, ℝ)` are closed, which is
what order-theoretic constructions in real Banach lattices of continuous functions require.
-/

public section

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [PartialOrder Y]
  [OrderClosedTopology Y]

/-- The pointwise order on `C(X, Y)` is closed in the compact-open topology when the order on `Y`
is closed. -/
instance instOrderClosedTopology : OrderClosedTopology C(X, Y) where
  isClosed_le' := by
    simp only [le_def, Set.ofPred_forall]
    exact isClosed_iInter fun a ↦ isClosed_le ((continuous_eval_const a).comp continuous_fst)
      ((continuous_eval_const a).comp continuous_snd)

end ContinuousMap
