/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Constructions

/-!
# Equal subgroups of a topological group

If two subgroups `A` and `B` of a topological group are equal, then the identity on elements is an
isomorphism of topological groups from `A` to `B`. This is Mathlib's `MulEquiv.subgroupCongr`
together with the continuity of both directions. It transports an isomorphism onto a subgroup along
another description of that subgroup, for instance from the range of a homomorphism to a group of
fixed points. For the restriction of an isomorphism of topological groups to subgroups which it
carries onto each other, see `ContinuousMulEquiv.ofSubgroups`.

## Main definitions

* `ContinuousMulEquiv.subgroupCongr`: the isomorphism `A ≃ₜ* B` for `A = B`, with its additive form
  `ContinuousAddEquiv.addSubgroupCongr`.
-/

public section

namespace ContinuousMulEquiv

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Equal subgroups are isomorphic as topological groups, by the identity on elements. This is
`MulEquiv.subgroupCongr` together with the continuity of both directions. -/
@[to_additive /-- Equal additive subgroups are isomorphic as topological additive groups, by the
identity on elements. This is `AddEquiv.addSubgroupCongr` together with the continuity of both
directions. -/]
def subgroupCongr {A B : Subgroup G} (h : A = B) : A ≃ₜ* B where
  toMulEquiv := MulEquiv.subgroupCongr h
  continuous_toFun := continuous_subtypeVal.subtype_mk _
  continuous_invFun := continuous_subtypeVal.subtype_mk _

/-- `ContinuousMulEquiv.subgroupCongr` is the identity on elements. -/
@[to_additive (attr := simp) /-- `ContinuousAddEquiv.addSubgroupCongr` is the identity on
elements. -/]
theorem coe_subgroupCongr_apply {A B : Subgroup G} (h : A = B) (a : A) :
    (subgroupCongr h a : G) = a :=
  (rfl)

/-- The inverse of `ContinuousMulEquiv.subgroupCongr` belongs to the reversed equality. -/
@[to_additive (attr := simp) /-- The inverse of `ContinuousAddEquiv.addSubgroupCongr` belongs to
the reversed equality. -/]
theorem subgroupCongr_symm {A B : Subgroup G} (h : A = B) :
    (subgroupCongr h).symm = subgroupCongr h.symm :=
  (rfl)

end ContinuousMulEquiv
