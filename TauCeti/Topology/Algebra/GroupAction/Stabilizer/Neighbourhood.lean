/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Tactic.TypeStar

/-!
# Stabilizers on a neighbourhood

If every element translating a neighbourhood to meet itself fixes its center, nearby stabilizers
are contained in the center stabilizer
(`TauCeti.MulAction.eventually_stabilizer_le_of_mem_nhds`).
-/

public section

open Filter MulAction Set Topology

namespace TauCeti

/-- If any element carrying a point of the neighbourhood `U` back into `U` fixes `x`, the
stabilizer of each sufficiently nearby point is contained in that of `x`. -/
theorem MulAction.eventually_stabilizer_le_of_mem_nhds {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] {x : X} {U : Set X} (hU : U ∈ 𝓝 x)
    (hslice : ∀ (g : G) (y : X), y ∈ U → g • y ∈ U → g ∈ stabilizer G x) :
    ∀ᶠ y in 𝓝 x, stabilizer G y ≤ stabilizer G x :=
  Filter.mem_of_superset hU fun y hy g hg ↦ hslice g y hy (by rwa [mem_stabilizer_iff.1 hg])

end TauCeti
