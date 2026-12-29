/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.CompactOpen

/-!
# Uniform convergence of bounded continuous functions and the compact-open topology

The inclusion of the bounded continuous functions `X →ᵇ Y`, with the topology of uniform
convergence, into `C(X, Y)`, with the compact-open topology, is continuous
(`BoundedContinuousFunction.continuous_toContinuousMap`). For compact `X` it is the inverse of
Mathlib's `ContinuousMap.equivBoundedOfCompact`.
-/

public section

open scoped BoundedContinuousFunction

namespace BoundedContinuousFunction

/-- Uniform convergence of bounded continuous functions implies convergence in the compact-open
topology. -/
@[fun_prop]
theorem continuous_toContinuousMap {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y] :
    Continuous (toContinuousMap : (X →ᵇ Y) → C(X, Y)) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_fst.eval continuous_snd)

end BoundedContinuousFunction
