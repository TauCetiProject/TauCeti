/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Topology.Order.OrderClosed

/-!
# The nonnegative cone of an ordered topological monoid

In an ordered monoid `M` with a topology in which the intervals `[a, ∞)` are closed, the submonoid
`Submonoid.oneLE M` of the elements `≥ 1` (resp. `AddSubmonoid.nonneg M` of the nonnegative
elements) is closed, so its inclusion into `M` is a closed embedding. For `M = ℝ` this carries
closed and compact sets between the times of a semiflow and the real line.

## Main results

* `Submonoid.isClosed_oneLE`, `AddSubmonoid.isClosed_nonneg`: the submonoid is closed.
* `Submonoid.isClosedEmbedding_coe_oneLE`, `AddSubmonoid.isClosedEmbedding_coe_nonneg`: its
  inclusion is a closed embedding.
-/

public section

open Topology

namespace Submonoid

variable (M : Type*) [Monoid M] [Preorder M] [MulLeftMono M] [TopologicalSpace M]
  [ClosedIciTopology M]

/-- The submonoid of the elements `≥ 1` is closed. -/
@[to_additive /-- The additive submonoid of the nonnegative elements is closed. -/]
theorem isClosed_oneLE : IsClosed (oneLE M : Set M) := by
  rw [coe_oneLE]
  exact isClosed_Ici

/-- The inclusion of the submonoid of the elements `≥ 1` is a closed embedding. -/
@[to_additive /-- The inclusion of the additive submonoid of the nonnegative elements is a closed
embedding. -/]
theorem isClosedEmbedding_coe_oneLE : IsClosedEmbedding ((↑) : oneLE M → M) :=
  (isClosed_oneLE M).isClosedEmbedding_subtypeVal

end Submonoid
