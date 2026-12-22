/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.GroupTheory.Coset.SubgroupOf

/-!
# The topology of the coset space of a subgroup inside the coset space of the group

For subgroups `H` and `K` of a topological group `G`, the injective map
`Subgroup.quotientSubgroupOfToQuotient : H ⧸ K.subgroupOf H → G ⧸ K` induced by the inclusion of `H`
is continuous, and it is a closed embedding if `K ≤ H` and `H` is closed in `G`.

## Main results

* `Subgroup.isClosedEmbedding_quotientSubgroupOfToQuotient`: it is a closed embedding if `K ≤ H` and
  `H` is closed.
-/

public section

open Topology

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The map `H ⧸ K.subgroupOf H → G ⧸ K` is continuous. -/
@[continuity, fun_prop]
theorem continuous_quotientSubgroupOfToQuotient (K H : Subgroup G) :
    Continuous (quotientSubgroupOfToQuotient K H) := by
  rw [(QuotientGroup.isQuotientMap_mk (K.subgroupOf H)).continuous_iff]
  exact (QuotientGroup.continuous_mk.comp continuous_subtypeVal).congr fun h ↦
    (quotientSubgroupOfToQuotient_apply_mk K H h).symm

/-- If `K ≤ H` and `H` is closed in `G`, then `H ⧸ K.subgroupOf H → G ⧸ K` is a closed
embedding. -/
theorem isClosedEmbedding_quotientSubgroupOfToQuotient {K H : Subgroup G} (hKH : K ≤ H)
    (hH : IsClosed (H : Set G)) : IsClosedEmbedding (quotientSubgroupOfToQuotient K H) := by
  refine .of_continuous_injective_isClosedMap (continuous_quotientSubgroupOfToQuotient K H)
    (quotientSubgroupOfToQuotient_injective K H) fun C hC ↦ ?_
  rw [← (QuotientGroup.isQuotientMap_mk K).isCoinducing.isClosed_preimage]
  -- The preimage in `G` of the image of `C` is the preimage of `C` in `H`, as `K ≤ H`.
  convert hH.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage QuotientGroup.continuous_mk)
    using 1
  ext g
  constructor
  · rintro ⟨q, hq, hg⟩
    induction q using QuotientGroup.induction_on with | _ h
    rw [quotientSubgroupOfToQuotient_apply_mk, QuotientGroup.eq] at hg
    have hgH : g ∈ H := by simpa using H.mul_mem h.property (hKH hg)
    refine ⟨⟨g, hgH⟩, ?_, rfl⟩
    have : ((⟨g, hgH⟩ : H) : H ⧸ K.subgroupOf H) = h :=
      (QuotientGroup.eq.2 (by simpa [mem_subgroupOf] using hg)).symm
    simpa [this] using hq
  · rintro ⟨h, hh, rfl⟩
    exact ⟨_, hh, quotientSubgroupOfToQuotient_apply_mk K H h⟩

end Subgroup
