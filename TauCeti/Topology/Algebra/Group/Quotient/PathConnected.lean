/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Connected.PathConnected

/-!
# Quotients of path-connected groups are path-connected

The quotient `G ⧸ S` of a path-connected group by a subgroup carries the quotient topology, so it
is path-connected by Mathlib's `Quotient.instPathConnectedSpace`
(`QuotientGroup.instPathConnectedSpace`, and `QuotientAddGroup.instPathConnectedSpace` for
additive groups). Instance search does not find that instance on `G ⧸ S` by itself, because the
quotient setoid is not syntactically visible.
-/

public section

namespace QuotientGroup

/-- The quotient of a path-connected group by a subgroup is path-connected. -/
@[to_additive /-- The quotient of a path-connected additive group by a subgroup is
path-connected. -/]
instance instPathConnectedSpace {G : Type*} [Group G] [TopologicalSpace G]
    [PathConnectedSpace G] (S : Subgroup G) : PathConnectedSpace (G ⧸ S) :=
  inferInstanceAs (PathConnectedSpace (Quotient _))

end QuotientGroup
