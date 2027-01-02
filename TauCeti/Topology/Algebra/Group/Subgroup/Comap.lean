/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.LocalAtTarget

/-!
# The topology of the preimage of a subgroup

For a homomorphism `f : G →* H` and a subgroup `K` of `H`, Mathlib's `MonoidHom.subgroupComap` is
the homomorphism from the preimage `K.comap f` to `K` induced by `f`. This file shows that it is a
closed embedding if `f` is one.

## Main results

* `Topology.IsClosedEmbedding.subgroupComap`: if `f` is a closed embedding, so is the induced
  homomorphism. There is an additive version.
-/

public section

namespace Topology

/-- If `f` is a closed embedding, so is the homomorphism that it induces from the preimage of a
subgroup to this subgroup. -/
@[to_additive /-- If `f` is a closed embedding, so is the homomorphism that it induces from the
preimage of an additive subgroup to this subgroup. -/]
theorem IsClosedEmbedding.subgroupComap {G H : Type*} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] {f : G →* H} (hf : IsClosedEmbedding f) (K : Subgroup H) :
    IsClosedEmbedding (f.subgroupComap K) :=
  -- `K.comap f` has the carrier `f ⁻¹' K` by definition, and both maps are the restriction of `f`.
  hf.restrictPreimage (K : Set H)

end Topology
