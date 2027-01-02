/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.IsUniformGroup.Constructions

/-!
# Uniform group structure on subgroups

Every subgroup-like subobject (`SubgroupClass` / `AddSubgroupClass`) of a uniform group inherits
the uniform group structure from the subspace uniformity (`SubgroupClass.isUniformGroup` and
`AddSubgroupClass.isUniformAddGroup`).

Mathlib's `Subgroup.isUniformGroup` and `AddSubgroup.isUniformAddGroup` are keyed only on
`Subgroup` and `AddSubgroup`, so typeclass search does not reach them at `Submodule`, `Subring`,
`Subalgebra`, `Subfield`, `Ideal`, or other `SubgroupClass` / `AddSubgroupClass` coercions. Keying
on `SubgroupClass` / `AddSubgroupClass` covers all of them uniformly, mirroring
`SubgroupClass.seminormedGroup` and `SubgroupClass.normedGroup` in
`Mathlib.Analysis.Normed.Group.Subgroup`.

## Main results

* `SubgroupClass.isUniformGroup`: every `SubgroupClass` subobject of a uniform group is a uniform
  group.
* `AddSubgroupClass.isUniformAddGroup`: every `AddSubgroupClass` subobject of a uniform additive
  group is a uniform additive group.
-/

public section

namespace SubgroupClass

/-- A subgroup-like subobject of a uniform group is a uniform group. -/
@[to_additive /-- An additive subgroup-like subobject of a uniform additive group is a uniform
additive group. -/]
instance (priority := 75) isUniformGroup {G S : Type*} [Group G] [UniformSpace G]
    [IsUniformGroup G] [SetLike S G] [SubgroupClass S G] (s : S) : IsUniformGroup s :=
  .comap (SubgroupClass.subtype s)

end SubgroupClass
