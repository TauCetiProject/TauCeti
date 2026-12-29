/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.MulAction
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Continuity of a commuting action on an orbit space

Let `K` and `L` act on a topological space `Z` by commuting actions. Then `L` acts on the space
`K \ Z` of `K`-orbits by translating representatives
(`MulAction.orbitRel.Quotient.instMulActionOfSMulCommClass`). If `K` acts by homeomorphisms, the
orbit projection is an open quotient map, and it stays one after taking the product with `L`; so
if the action of `L` on `Z` is continuous, its action on `K \ Z` is continuous too
(`MulAction.orbitRel.Quotient.instContinuousSMulOfSMulCommClass`).

The example to keep in mind is a group `G` acting by right translation, that is through `Gᵐᵒᵖ`, on
the space `Γ \ G` of right cosets of a subgroup.
-/

public section

namespace MulAction.orbitRel.Quotient

/-- A continuous action on `Z` that commutes with an action of `K` by homeomorphisms descends to a
continuous action on the space of `K`-orbits. -/
@[to_additive /-- A continuous additive action on `Z` that commutes with an additive action of `K`
by homeomorphisms descends to a continuous additive action on the space of `K`-orbits. -/]
instance instContinuousSMulOfSMulCommClass {L K Z : Type*} [Group K] [TopologicalSpace Z]
    [MulAction K Z] [ContinuousConstSMul K Z] [TopologicalSpace L] [SMul L Z] [SMulCommClass L K Z]
    [ContinuousSMul L Z] : ContinuousSMul L (orbitRel.Quotient K Z) where
  continuous_smul := by
    rw [← (IsOpenQuotientMap.id.prodMap
      (isOpenQuotientMap_quotientMk (Γ := K) (T := Z))).continuous_comp_iff, smul_comp_prodMap_mk]
    exact continuous_quot_mk.comp continuous_smul

end MulAction.orbitRel.Quotient
