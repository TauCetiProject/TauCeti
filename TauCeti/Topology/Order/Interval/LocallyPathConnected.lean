/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Order.Real
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Local path-connectedness of closed real intervals

A closed interval `[a, b]` of `ℝ` is a convex subset of `ℝ`, so it is locally path connected
(`Set.Icc.locallyPathConnectedSpace`). Products of intervals, such as rectangles, inherit this
from Mathlib's product instance. Contractibility of nonempty closed intervals is in
`TauCeti.Topology.Order.Interval.Contractible`.
-/

public section

namespace Set.Icc

variable {a b : ℝ}

/-- The interval `[a, b]` is locally path connected, as a convex subset of `ℝ`. -/
instance locallyPathConnectedSpace : LocallyPathConnectedSpace (Icc a b) :=
  Convex.locallyPathConnectedSpace ℝ (convex_Icc a b)

end Set.Icc
