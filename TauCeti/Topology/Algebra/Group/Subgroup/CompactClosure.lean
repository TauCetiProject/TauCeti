/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Subgroups with compact closure

The topological closure of a compact subgroup of a topological group is compact, also if the group
is not Hausdorff and the subgroup is not closed. As an instance, this lets a statement about a
subgroup `K` with compact closure, with the hypothesis `[CompactSpace K.topologicalClosure]`, apply
to every compact subgroup by instance search.

## Main results

* `Subgroup.instCompactSpaceTopologicalClosure`: the topological closure of a compact subgroup is
  compact. There is an additive version.
-/

public section

namespace Subgroup

/-- The topological closure of a compact subgroup is compact. The group need not be Hausdorff. -/
@[to_additive /-- The topological closure of a compact additive subgroup is compact. The group need
not be Hausdorff. -/]
instance instCompactSpaceTopologicalClosure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K : Subgroup G) [CompactSpace K] : CompactSpace K.topologicalClosure :=
  isCompact_iff_compactSpace.mp (isCompact_iff_compactSpace.mpr ‹CompactSpace K›).closure

end Subgroup
