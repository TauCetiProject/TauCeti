/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.GroupTheory.GroupAction.Quotient.Hom

/-!
# Continuity of the maps of coset spaces induced by a homomorphism

A homomorphism `f : G' → G` that sends a subgroup `H'` into a subgroup `H` induces the equivariant
map `Subgroup.quotientMapₑ` from `G' ⧸ H'` to `G ⧸ H`. It is continuous for the quotient topologies
if `f` is continuous. The subgroups need not be normal.

## Main results

* `Subgroup.continuous_quotientMapₑ`: the map `G' ⧸ H' → G ⧸ H` is continuous.
-/

public section

namespace Subgroup

/-- The map `G' ⧸ H' → G ⧸ H` of coset spaces induced by a continuous homomorphism is continuous. -/
theorem continuous_quotientMapₑ {G G' : Type*} [Group G] [TopologicalSpace G] [Group G']
    [TopologicalSpace G'] {H : Subgroup G} {H' : Subgroup G'} {f : G' →* G} (hf : Continuous f)
    (h : H' ≤ H.comap f) : Continuous (H.quotientMapₑ f h) :=
  (QuotientGroup.isQuotientMap_mk H').continuous_iff.2 <|
    (QuotientGroup.continuous_mk.comp hf).congr fun g ↦ (quotientMapₑ_mk f h g).symm

end Subgroup
