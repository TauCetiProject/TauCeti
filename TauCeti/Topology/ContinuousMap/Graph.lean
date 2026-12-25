/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CompactOpen

/-!
# Continuous maps with graph in an open set

For an open subset `W` of `X × Y` and a compact subset `K` of `X`, the continuous maps `f : X → Y`
whose graph over `K` lies in `W` form an open set for the compact-open topology. For compact `X` and
`K = univ` these sets are the neighbourhoods of maps on which charts of mapping spaces are defined.

## Main results

* `ContinuousMap.isOpen_setOf_forall_prodMk_mem`: this set is open.
-/

public section

open Set Topology

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [LocallyCompactPair X Y]

/-- The continuous maps whose graph over a compact set `K` lies in an open subset `W` of `X × Y`
form an open set for the compact-open topology. -/
theorem isOpen_setOf_forall_prodMk_mem {K : Set X} (hK : IsCompact K) {W : Set (X × Y)}
    (hW : IsOpen W) : IsOpen {f : C(X, Y) | ∀ x ∈ K, (x, f x) ∈ W} :=
  isOpen_iff_eventually.2 fun f hf ↦ hK.eventually_forall_of_forall_eventually fun x hx ↦
    ((by fun_prop : Continuous fun q : C(X, Y) × X ↦ (q.2, q.1 q.2)).tendsto (f, x)).eventually
      (hW.mem_nhds (hf x hx))

end ContinuousMap
