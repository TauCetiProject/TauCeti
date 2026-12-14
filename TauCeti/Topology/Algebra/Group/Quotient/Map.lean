/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Continuity of induced maps of quotient groups

A continuous homomorphism `f : G → H` carrying a normal subgroup `N` of `G` into a normal subgroup
`M` of `H` induces a continuous homomorphism `G ⧸ N → H ⧸ M` of the quotient groups, with their
quotient topologies. Images of invariant measures on compact quotients, such as the quotients of
adelic vectors by rational vectors, are computed along these maps.

## Main results

* `QuotientGroup.continuous_map`, `QuotientAddGroup.continuous_map`: the induced map of quotients
  is continuous.
-/

public section

namespace QuotientGroup

/-- The homomorphism of quotients induced by a continuous homomorphism is continuous. -/
@[to_additive /-- The additive homomorphism of quotients induced by a continuous additive
homomorphism is continuous. -/]
theorem continuous_map {G H : Type*} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] (N : Subgroup G) [N.Normal] (M : Subgroup H)
    [M.Normal] (f : G →* H) (hf : Continuous f) (h : N ≤ M.comap f) :
    Continuous (map N M f h) :=
  (isQuotientMap_mk N).continuous_iff.2 <| by
    simpa only [Function.comp_def, map_mk] using continuous_mk.comp hf

end QuotientGroup
