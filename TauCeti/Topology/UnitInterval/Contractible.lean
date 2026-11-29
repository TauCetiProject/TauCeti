/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval
public import TauCeti.Topology.Order.Interval.Contractible

/-!
# The unit interval is contractible

The unit interval `[0, 1]` is the case `a = 0`, `b = 1` of the contractible closed interval
`[a, b]` (`Set.Icc.contractibleSpace`).
-/

public section

namespace unitInterval

/-- The unit interval is contractible, as a nonempty closed interval `[0, 1]`. -/
instance contractibleSpace : ContractibleSpace unitInterval :=
  Set.Icc.contractibleSpace

end unitInterval
