/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.Subgroup
public import TauCeti.GroupTheory.Coset.SubgroupOf
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.Topology.Algebra.Group.Quotient.MapComap
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# The topology of the coset space of a subgroup inside the coset space of the group

For subgroups `H` and `K` of a topological group `G`, the injective map
`Subgroup.quotientSubgroupOfToQuotient : H ⧸ K.subgroupOf H → G ⧸ K` induced by the inclusion of `H`
is continuous, and it is a closed embedding if `K ≤ H` and `H` is closed in `G`.

## Main results

* `Subgroup.isClosedEmbedding_quotientSubgroupOfToQuotient`: it is a closed embedding if `K ≤ H` and
  `H` is closed.
* `Subgroup.isClosed_of_compactSpace_quotient_subgroupOf`: a subgroup that is compact modulo a
  closed subgroup of `G` contained in it is closed.
* `Subgroup.compactSpace_quotient_subgroupOf_of_le_topologicalClosure`: a subgroup of the closure of
  `K` that contains `K` is compact modulo `K`.
* `Subgroup.compactSpace_quotient_subgroupOf_sup`: `N ⊔ K` is compact modulo `N` if `K` is
  compact modulo `N ∩ K` and normalizes `N`.
* `Subgroup.compactSpace_quotient_subgroupOf_of_subset_mul`: a closed subgroup `H` containing `K` is
  compact modulo `K` if `H ⊆ K * C` for a compact subset `C` of `G`.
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
  rw [quotientSubgroupOfToQuotient_eq_mapComap]
  exact TauCeti.QuotientGroup.continuous_mapComap H.continuous_subtype K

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

/-- **A subgroup that is compact modulo a closed subgroup is closed.** Let `K ≤ H` be subgroups of a
topological group `G`. If `K` is closed in `G` and `H ⧸ K.subgroupOf H` is compact, then `H` is
closed in `G`. -/
@[to_additive /-- **An additive subgroup that is compact modulo a closed subgroup is closed.** Let
`K ≤ H` be subgroups of a topological additive group `G`. If `K` is closed in `G` and
`H ⧸ K.addSubgroupOf H` is compact, then `H` is closed in `G`. -/]
theorem isClosed_of_compactSpace_quotient_subgroupOf [IsTopologicalGroup G] {K H : Subgroup G}
    (hKH : K ≤ H) (hK : IsClosed (K : Set G)) [CompactSpace (H ⧸ K.subgroupOf H)] :
    IsClosed (H : Set G) := by
  -- `H` is the preimage of a compact subset of the Hausdorff space `G ⧸ K`, the range of the map
  -- `H ⧸ K → G ⧸ K`. That map is written out because `quotientSubgroupOfToQuotient` has no additive
  -- form.
  have hr (a b : H) (hab : QuotientGroup.leftRel (K.subgroupOf H) a b) :
      QuotientGroup.leftRel K (a : G) b := by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    exact mem_subgroupOf.1 hab
  have hc : IsCompact ((QuotientGroup.mk : G → G ⧸ K) '' H) := by
    convert isCompact_range (continuous_subtypeVal.quotient_map' hr) using 1
    ext q
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨_, Quotient.map'_mk'' _ hr ⟨h, hh⟩⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨h, h.property, (Quotient.map'_mk'' _ hr h).symm⟩
  have h := hc.isClosed.preimage QuotientGroup.continuous_mk
  have hmul : (H : Set G) * K = H :=
    (Set.mul_subset_iff.2 fun h hh k hk ↦ H.mul_mem hh (hKH hk)).antisymm
      (Set.subset_mul_left _ K.one_mem)
  rwa [QuotientGroup.preimage_image_mk_eq_mul, hmul] at h

/-- If `K ≤ H` and `H` lies in the closure of `K`, then `H` is compact modulo `K`: the coset space
is indiscrete. -/
@[to_additive /-- If `K ≤ H` and `H` lies in the closure of `K`, then `H` is compact modulo `K`: the
coset space is indiscrete. -/]
theorem compactSpace_quotient_subgroupOf_of_le_topologicalClosure [IsTopologicalGroup G]
    {K H : Subgroup G} (hKH : K ≤ H) (hH : H ≤ K.topologicalClosure) :
    CompactSpace (H ⧸ K.subgroupOf H) := by
  have hd : Dense (K.subgroupOf H : Set H) := fun x ↦ by
    rw [closure_subtype, ← coe_subtype, ← coe_map, subgroupOf_map_subtype, inf_eq_left.2 hKH]
    exact hH x.property
  have := QuotientGroup.indiscreteTopology_of_dense hd
  infer_instance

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

/-- Let `H` be a closed subgroup of `G` with continuous inversion that contains `K`. If the left
`K`-translates of a compact subset `C` of `G` cover `H`, then `H` is compact modulo `K`. The set `C`
need not lie in `H`. -/
@[to_additive /-- Let `H` be a closed subgroup of `G` with continuous negation that contains `K`. If
the left `K`-translates of a compact subset `C` of `G` cover `H`, then `H` is compact modulo `K`.
The set `C` need not lie in `H`. -/]
theorem compactSpace_quotient_subgroupOf_of_subset_mul {K H : Subgroup G} [ContinuousInv H]
    (hKH : K ≤ H) (hH : IsClosed (H : Set G)) {C : Set G} (hC : IsCompact C)
    (hHC : (H : Set G) ⊆ K * C) : CompactSpace (H ⧸ K.subgroupOf H) := by
  refine QuotientGroup.compactSpace_of_isCompact_subgroup_mul_eq_univ
    (hH.isClosedEmbedding_subtypeVal.isCompact_preimage hC) (Set.eq_univ_of_forall fun h ↦ ?_)
  obtain ⟨k, hk, c, hc, hkc⟩ := Set.mem_mul.1 (hHC h.property)
  -- `c = k⁻¹ h` lies in `H`, since `k` and `h` do
  have hcH : c ∈ H := (H.mul_mem_cancel_left (hKH hk)).1 (hkc ▸ h.property)
  exact Set.mem_mul.2 ⟨⟨k, hKH hk⟩, mem_subgroupOf.2 hk, ⟨c, hcH⟩, hc, Subtype.ext hkc⟩

end Subgroup
