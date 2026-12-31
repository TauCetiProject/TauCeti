/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.GroupTheory.Coset.SubgroupOf
public import TauCeti.GroupTheory.GroupAction.Quotient.Hom
import TauCeti.GroupTheory.Coset.Basic

/-!
# The topology of maps between coset spaces

For subgroups `H` and `K` of a topological group `G`, the injective map
`Subgroup.quotientSubgroupOfToQuotient : H ⧸ K.subgroupOf H → G ⧸ K` induced by the inclusion of `H`
is continuous, and it is a closed embedding if `K ≤ H` and `H` is closed in `G`. More generally, the
map `Subgroup.quotientMapₑ` of coset spaces induced by a continuous homomorphism is continuous.

## Main results

* `Subgroup.continuous_quotientMapₑ`: a continuous homomorphism induces continuous maps of coset
  spaces.
* `Subgroup.isClosedEmbedding_quotientSubgroupOfToQuotient`: it is a closed embedding if `K ≤ H` and
  `H` is closed.
* `Subgroup.compactSpace_quotient_subgroupOf_sup`: `N ⊔ K` is compact modulo `N` if `K` is
  compact modulo `N ∩ K` and normalizes `N`.
-/

public section

open Topology

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The map `G' ⧸ H' → G ⧸ H` of coset spaces induced by a continuous homomorphism `f : G' → G` with
`f H' ≤ H` is continuous. -/
@[continuity, fun_prop]
theorem continuous_quotientMapₑ {G' : Type*} [Group G'] [TopologicalSpace G'] {H' : Subgroup G'}
    {H : Subgroup G} {f : G' →* G} (hf : Continuous f) (h : H' ≤ H.comap f) :
    Continuous (H.quotientMapₑ f h) :=
  (QuotientGroup.isQuotientMap_mk H').continuous_iff.2 <|
    (QuotientGroup.continuous_mk.comp hf).congr fun x ↦ (quotientMapₑ_mk f h x).symm

/-- The map `H ⧸ K.subgroupOf H → G ⧸ K` is continuous. -/
@[continuity, fun_prop]
theorem continuous_quotientSubgroupOfToQuotient (K H : Subgroup G) :
    Continuous (quotientSubgroupOfToQuotient K H) :=
  -- it is the map induced by the inclusion of `H`
  (continuous_quotientMapₑ (f := H.subtype) continuous_subtypeVal le_rfl).congr fun q ↦
    QuotientGroup.induction_on q fun h ↦
      (quotientMapₑ_mk _ _ h).trans (quotientSubgroupOfToQuotient_apply_mk K H h).symm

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

/-- Let `K` be a subgroup that normalizes the subgroup `N`. If `K` is compact modulo `N ∩ K`, for
instance compact, then the product `N ⊔ K` is compact modulo `N`, as a continuous image of
`K ⧸ N ∩ K`. -/
theorem compactSpace_quotient_subgroupOf_sup {N K : Subgroup G} [CompactSpace (K ⧸ N.subgroupOf K)]
    (hKN : K ≤ normalizer (N : Set G)) : CompactSpace (↥(N ⊔ K) ⧸ N.subgroupOf (N ⊔ K)) := by
  have hle : K ≤ N ⊔ K := le_sup_right
  have hs := quotientSubgroupOfEmbeddingOfLE_surjective_of_subset_mul N hle (by
    rw [sup_comm, coe_mul_of_left_le_normalizer_right K N hKN])
  have he : quotientSubgroupOfEmbeddingOfLE N hle ∘ QuotientGroup.mk =
      QuotientGroup.mk ∘ inclusion hle :=
    funext fun k ↦ quotientSubgroupOfEmbeddingOfLE_apply_mk N hle k
  refine hs.compactSpace ((QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ?_)
  rw [he]
  exact QuotientGroup.continuous_mk.comp (continuous_inclusion hle)

end Subgroup
