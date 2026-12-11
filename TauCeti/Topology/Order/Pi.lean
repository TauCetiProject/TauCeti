/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.OrderClosed

/-!
# Strict coordinatewise bounds near a point of a finite product

In a finite product of linearly ordered spaces with closed lower rays, a strict lower bound that
holds in every coordinate at `p` keeps holding in every coordinate at all points near `p`. The
coordinatewise order on a product makes `a < p` weaker than this, so Mathlib's
`eventually_gt_nhds` does not give it directly.

## Main results

* `TauCeti.eventually_forall_gt_nhds`: if `a i < p i` for every `i`, then `a i < q i` for every `i`
  and every `q` near `p`.
-/

public section

open Filter Topology

namespace TauCeti

variable {ι : Type*} {π : ι → Type*} [Finite ι] [∀ i, TopologicalSpace (π i)]
  [∀ i, LinearOrder (π i)] [∀ i, ClosedIicTopology (π i)]

/-- In a finite product, a strict lower bound in every coordinate at `p` holds in every coordinate
near `p`. This is the coordinatewise form of Mathlib's `eventually_gt_nhds`. -/
theorem eventually_forall_gt_nhds {a p : ∀ i, π i} (h : ∀ i, a i < p i) :
    ∀ᶠ q in 𝓝 p, ∀ i, a i < q i :=
  eventually_all.2 fun i => (continuous_apply i).continuousAt.eventually (eventually_gt_nhds (h i))

end TauCeti
