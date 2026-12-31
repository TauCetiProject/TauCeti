/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Compact
import TauCeti.Topology.Order.Interval.Compact

/-!
# Lower rays as compact spaces

In a preorder with a least element and compact closed intervals, such as `[0, ∞)`, the lower ray
`Iic a` is a compact space. This is the instance form of `TauCeti.isCompact_Iic`; it makes the
continuous functions on `[0, a]` a metric space.
-/

public section

open Set

namespace TauCeti

/-- In a preorder with a least element and compact closed intervals, the lower ray `Iic a` is a
compact space. -/
instance compactSpace_Iic {X : Type*} [Preorder X] [OrderBot X] [TopologicalSpace X]
    [CompactIccSpace X] (a : X) : CompactSpace (Iic a) :=
  isCompact_iff_compactSpace.1 isCompact_Iic

end TauCeti
