/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Commuting actions by continuous maps on an orbit space

If an action of `L` on a space `Z` commutes with an action of a group `K`, then `L` acts on the
space of `K`-orbits. This file shows that `L` acts there by continuous maps if it does so on `Z`. No
topology on `L` and no continuity of the action of `K` is needed. For instance, an element `g` of a
group `G` acts by a continuous map on the space `Γ \ G` as soon as right multiplication by `g` is
continuous on `G`.

The statement for a jointly continuous action of a space `L` is
`MulAction.orbitRel.Quotient.instContinuousSMulOfSMulCommClass`, in
`TauCeti.Topology.Algebra.GroupAction.Quotient`.

## Main results

* `MulAction.orbitRel.Quotient.instContinuousConstSMulOfSMulCommClass`: the action of `L` on the
  space of `K`-orbits is by continuous maps, with its additive version.
-/

public section

namespace MulAction.orbitRel.Quotient

/-- An action on `Z` by continuous maps that commutes with an action of `K` descends to an action by
continuous maps on the space of `K`-orbits. -/
@[to_additive /-- An additive action on `Z` by continuous maps that commutes with an additive action
of `K` descends to an additive action by continuous maps on the space of `K`-orbits. -/]
instance instContinuousConstSMulOfSMulCommClass {L K Z : Type*} [Group K] [TopologicalSpace Z]
    [MulAction K Z] [SMul L Z] [SMulCommClass L K Z] [ContinuousConstSMul L Z] :
    ContinuousConstSMul L (orbitRel.Quotient K Z) where
  continuous_const_smul l :=
    isQuotientMap_quot_mk.continuous_iff.2 <|
      (continuous_quot_mk.comp (continuous_const_smul l)).congr fun z ↦ (smul_mk l z).symm

end MulAction.orbitRel.Quotient
