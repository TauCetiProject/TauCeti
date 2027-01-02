/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Local compactness of the intersection with a closed subgroup

For subgroups `H` and `K` of a group with a topology, `H.subgroupOf K` is the intersection `H ⊓ K`,
as a subgroup of `K`. If `H` is locally compact and `K` is closed, it is locally compact. For
`H ≤ K` no assumption on `K` is needed (`Subgroup.locallyCompactSpace_subgroupOf`).

## Main results

* `Subgroup.locallyCompactSpace_subgroupOf_of_isClosed`: the statement above. There is an additive
  version.
-/

public section

open Topology

namespace Subgroup

/-- If `H` is a locally compact subgroup and `K` is a closed subgroup, the intersection of `H` and
`K` is locally compact, as a subgroup of `K`. -/
@[to_additive /-- If `H` is a locally compact additive subgroup and `K` is a closed additive
subgroup, the intersection of `H` and `K` is locally compact, as an additive subgroup of `K`. -/]
theorem locallyCompactSpace_subgroupOf_of_isClosed {G : Type*} [Group G] [TopologicalSpace G]
    {H K : Subgroup G} [LocallyCompactSpace H] (hK : IsClosed (K : Set G)) :
    LocallyCompactSpace (H.subgroupOf K) := by
  -- The intersection is a closed subset of `H`.
  let f : H.subgroupOf K → H := fun u ↦ ⟨u, u.property⟩
  have hf : IsClosedEmbedding f := by
    refine ⟨⟨?_, fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun u : H ↦ (u : G)) h))⟩, ?_⟩
    · exact IsInducing.subtypeVal.of_comp_iff.1
        (IsInducing.subtypeVal.comp IsInducing.subtypeVal : IsInducing fun
          u : H.subgroupOf K ↦ (u : G))
    · have hr : Set.range f = Subtype.val ⁻¹' (K : Set G) :=
        Set.ext fun u ↦ ⟨fun ⟨v, hv⟩ ↦ hv ▸ v.val.property,
          fun hu ↦ ⟨⟨⟨u, hu⟩, u.property⟩, rfl⟩⟩
      exact hr ▸ hK.preimage continuous_subtypeVal
  exact hf.locallyCompactSpace

end Subgroup
