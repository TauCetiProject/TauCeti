/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.GroupTheory.Coset.SubgroupOf

/-!
# The topology of the coset space of a subgroup inside the coset space of the group

For subgroups `H` and `K` of a topological group `G`, the injective map
`Subgroup.quotientSubgroupOfToQuotient : H ⧸ K.subgroupOf H → G ⧸ K` induced by the inclusion of `H`
is continuous. It is a closed embedding if `K ≤ H` and `H` is closed in `G`, and a homeomorphism if
`H` is compact, `K` is closed and `G = H K`.

## Main definitions

* `Subgroup.quotientSubgroupOfHomeomorph`: the homeomorphism `H ⧸ K.subgroupOf H ≃ₜ G ⧸ K` for a
  compact subgroup `H` and a closed subgroup `K` with `G = H K`.

## Main results

* `Subgroup.isClosedEmbedding_quotientSubgroupOfToQuotient`: it is a closed embedding if `K ≤ H` and
  `H` is closed.
-/

public section

open Topology
open scoped Pointwise

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The map `H ⧸ K.subgroupOf H → G ⧸ K` is continuous. -/
@[continuity, fun_prop]
theorem continuous_quotientSubgroupOfToQuotient (K H : Subgroup G) :
    Continuous (quotientSubgroupOfToQuotient K H) := by
  rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff, quotientSubgroupOfToQuotient_comp_mk]
  exact QuotientGroup.continuous_mk.comp continuous_subtypeVal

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

/-- **`H ⧸ (H ∩ K) ≃ₜ G ⧸ K`** for a compact subgroup `H` and a closed subgroup `K` of a topological
group `G = H K`: the homeomorphism induced by the inclusion of `H`. -/
noncomputable def quotientSubgroupOfHomeomorph [IsTopologicalGroup G] {K H : Subgroup G}
    (hH : IsCompact (H : Set G)) (hK : IsClosed (K : Set G))
    (h : (H : Set G) * (K : Set G) = Set.univ) : H ⧸ K.subgroupOf H ≃ₜ G ⧸ K :=
  have := isCompact_iff_compactSpace.1 hH
  have : IsClosed (K : Set G) := hK
  (continuous_quotientSubgroupOfToQuotient K H).homeoOfEquivCompactToT2
    (f := .ofBijective _
      ⟨quotientSubgroupOfToQuotient_injective K H, quotientSubgroupOfToQuotient_surjective h⟩)

@[simp]
theorem coe_quotientSubgroupOfHomeomorph [IsTopologicalGroup G] {K H : Subgroup G}
    (hH : IsCompact (H : Set G)) (hK : IsClosed (K : Set G))
    (h : (H : Set G) * (K : Set G) = Set.univ) :
    ⇑(quotientSubgroupOfHomeomorph hH hK h) = quotientSubgroupOfToQuotient K H :=
  (rfl)

end Subgroup
