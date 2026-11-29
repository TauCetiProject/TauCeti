/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Order.Real
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Contractibility and local path-connectedness of closed real intervals

A closed interval `[a, b]` of `ℝ` is a convex subset of `ℝ`, so it is locally path connected
(`Set.Icc.locallyPathConnectedSpace`) and, when it is nonempty, contractible
(`Set.Icc.contractibleSpace`). Products of intervals, such as rectangles, inherit both properties
from Mathlib's product instances.
-/

public section

namespace Set.Icc

variable {a b : ℝ}

/-- A nonempty interval `[a, b]` is contractible, as a nonempty convex subset of `ℝ`. The
hypothesis is found, for instance, from `Fact (a ≤ b)`. -/
instance contractibleSpace [Nonempty (Icc a b)] : ContractibleSpace (Icc a b) :=
  (convex_Icc a b).contractibleSpace (nonempty_coe_sort.1 ‹_›)

/-- The interval `[a, b]` is locally path connected, as a convex subset of `ℝ`. -/
instance locallyPathConnectedSpace : LocallyPathConnectedSpace (Icc a b) :=
  Convex.locallyPathConnectedSpace ℝ (convex_Icc a b)

end Set.Icc
