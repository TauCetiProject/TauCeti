/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Order.Basic
import TauCeti.Topology.Algebra.Module.AddSMul

/-!
# Short segments stay in a neighbourhood

Let `s` be a neighbourhood of a point `b` of a topological module over a linearly ordered semiring
with the order topology. For each time `t` close to `0`, of either sign, the segment from `b` to
`b + t • w` lies in `s`.

## Main results

* `TauCeti.eventually_forall_uIcc_add_smul_mem`: short segments from `b` lie in `s`.
-/

public section

open Filter Set Topology

namespace TauCeti

/-- For a neighbourhood `s` of `b` and each time `t` close to `0`, of either sign, the segment from
`b` to `b + t • w` lies in `s`. -/
theorem eventually_forall_uIcc_add_smul_mem {R E : Type*} [Zero R] [LinearOrder R]
    [TopologicalSpace R] [OrderTopology R] [AddZeroClass E] [TopologicalSpace E]
    [SeparatelyContinuousAdd E] [SMulWithZero R E] [ContinuousSMul R E] {s : Set E} {b : E}
    (hs : s ∈ 𝓝 b) (w : E) : ∀ᶠ t in 𝓝 (0 : R), ∀ r ∈ uIcc 0 t, b + r • w ∈ s := by
  have h : ∀ᶠ r in 𝓝 (0 : R), b + r • w ∈ s := by
    simpa only [nhdsWithin_univ] using (tendsto_add_smul_nhdsWithin_zero univ b w).eventually_mem hs
  exact (tendsto_const_nhds.uIcc tendsto_id).eventually (eventually_smallSets_forall.2 h)

end TauCeti
