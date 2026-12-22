/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# The coset space of a subgroup inside the coset space of the group

For subgroups `H` and `K` of a group `G`, the inclusion of `H` induces an injective map
`H ⧸ K.subgroupOf H → G ⧸ K`, sending the coset of `h` to the coset of `h`. For a topological group
the map is continuous, and it is a closed embedding if `K ≤ H` and `H` is closed in `G`.

## Main definitions

* `Subgroup.quotientSubgroupOfToQuotient`: the map `H ⧸ K.subgroupOf H → G ⧸ K`.

## Main results

* `Subgroup.isClosedEmbedding_quotientSubgroupOfToQuotient`: it is a closed embedding if `K ≤ H` and
  `H` is closed.
-/

public section

open Topology

namespace Subgroup

variable {G : Type*} [Group G]

/-- The map `H ⧸ K.subgroupOf H → G ⧸ K` induced by the inclusion of a subgroup `H` of `G`. -/
def quotientSubgroupOfToQuotient (K H : Subgroup G) (q : H ⧸ K.subgroupOf H) : G ⧸ K :=
  Quotient.map' (fun h : H ↦ (h : G)) (fun a b h ↦ by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    simpa [mem_subgroupOf] using h) q

/-- The induced map sends the coset of `h` to the coset of `h`. -/
@[simp]
theorem quotientSubgroupOfToQuotient_mk (K H : Subgroup G) (h : H) :
    quotientSubgroupOfToQuotient K H (h : H ⧸ K.subgroupOf H) = ((h : G) : G ⧸ K) :=
  (rfl)

/-- The map `H ⧸ K.subgroupOf H → G ⧸ K` is injective. -/
theorem quotientSubgroupOfToQuotient_injective (K H : Subgroup G) :
    Function.Injective (quotientSubgroupOfToQuotient K H) := by
  intro a b
  induction a using QuotientGroup.induction_on with | _ a
  induction b using QuotientGroup.induction_on with | _ b
  simp [QuotientGroup.eq, mem_subgroupOf]

variable [TopologicalSpace G]

/-- The map `H ⧸ K.subgroupOf H → G ⧸ K` is continuous. -/
@[continuity, fun_prop]
theorem continuous_quotientSubgroupOfToQuotient (K H : Subgroup G) :
    Continuous (quotientSubgroupOfToQuotient K H) :=
  (QuotientGroup.continuous_mk.comp continuous_subtypeVal).quotient_lift _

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
    rw [quotientSubgroupOfToQuotient_mk, QuotientGroup.eq] at hg
    have hgH : g ∈ H := by simpa using H.mul_mem h.property (hKH hg)
    refine ⟨⟨g, hgH⟩, ?_, rfl⟩
    have : ((⟨g, hgH⟩ : H) : H ⧸ K.subgroupOf H) = h :=
      (QuotientGroup.eq.2 (by simpa [mem_subgroupOf] using hg)).symm
    simpa [this] using hq
  · rintro ⟨h, hh, rfl⟩
    exact ⟨_, hh, quotientSubgroupOfToQuotient_mk K H h⟩

end Subgroup
