/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Membership in the underlying subgroup of a closed subgroup

The topological group instances are found on the type `↥H.toSubgroup` of a closed subgroup `H`,
whose elements carry a proof of `g ∈ H.toSubgroup`. The simp lemma here turns this into `g ∈ H`, the
form in which the membership lemmas of particular closed subgroups are stated.

## Main results

* `ClosedSubgroup.mem_toSubgroup`: membership in `H.toSubgroup` is membership in `H`.
-/

public section

/-- Membership in the underlying subgroup of a closed subgroup is membership in the closed
subgroup. -/
@[to_additive (attr := simp) /-- Membership in the underlying additive subgroup of a closed additive
subgroup is membership in the closed additive subgroup. -/]
theorem ClosedSubgroup.mem_toSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    {H : ClosedSubgroup G} {g : G} : g ∈ H.toSubgroup ↔ g ∈ H :=
  Iff.rfl
