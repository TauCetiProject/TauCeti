/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Closed subgroups of a commutative group are commutative

Mathlib has this instance for subgroups. It does not apply to the type `↥H` of elements of a closed
subgroup `H`, which comes from the `SetLike` structure on closed subgroups.

## Main results

* `ClosedSubgroup.instIsMulCommutative`: a closed subgroup of a commutative group is commutative.
-/

public section

/-- A closed subgroup of a commutative group is commutative. -/
@[to_additive /-- A closed additive subgroup of a commutative additive group is commutative. -/]
instance ClosedSubgroup.instIsMulCommutative {G : Type*} [Group G] [TopologicalSpace G]
    [IsMulCommutative G] (H : ClosedSubgroup G) : IsMulCommutative H :=
  .of_setLike_mul_comm fun a _ b _ ↦ mul_comm' a b
