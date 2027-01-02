/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Group.Quotient.SubgroupOf
import TauCeti.Topology.Compactness.LocallyCompact

/-!
# Compact lifts along subgroup quotient maps

The open-map lifting lemmas give `QuotientGroup.exists_isCompact_subset_image_mk` for compact
subsets of coset spaces, and `QuotientGroup.exists_isCompact_image_mk_eq` gives exact compact
lifts when the coset space is Hausdorff. Both results have additive versions.

For subgroups `M ≤ H` with `H ⧸ M` compact, the projection `G ⧸ M → G ⧸ H` is proper
(`Subgroup.isProperMap_quotientMapOfLE`). So if `H` is compact modulo `H ⊓ N`, the preimage in `G`
of a compact subset of `G ⧸ H` has compact image in `G ⧸ N`
(`Subgroup.isCompact_image_mk_preimage_mk`). If moreover `M` is closed in `G`, then so is `H`
(`Subgroup.isClosed_of_le_of_compactSpace_quotient`, with an additive version).

In a compact group the projection to the quotient by a closed normal subgroup is a closed map, so
the image of a closed subgroup is closed (`QuotientGroup.isClosed_map_mk'`).

The kernel of that projection, as a continuous homomorphism, is the subgroup, so it is compact
(`QuotientTopGroup.compactSpace_ker_mk`).

For a closed normal subgroup `V` and a compact subgroup `W`, the algebraic isomorphism
`W ⧸ V.subgroupOf W ≃* W.map (mk' V)` of `Subgroup.quotientSubgroupOfMulEquivMap` is an isomorphism
of topological groups (`Subgroup.quotientSubgroupOfEquivMapOfCompactSpace`): it is continuous
(`Subgroup.continuous_quotientSubgroupOfMulEquivMap`), and a continuous bijection from a compact
space to a Hausdorff one is a homeomorphism (`ContinuousMulEquiv.ofBijectiveOfCompact`). This is
the compact counterpart of `Subgroup.quotientSubgroupOfEquivMap`, which treats an open `V`.
-/

public section

open Set

namespace QuotientGroup

/-- In a weakly locally compact group with separately continuous multiplication, every compact set
in a subgroup quotient is contained in the image of a compact set under the quotient projection. -/
@[to_additive /-- In a weakly locally compact additive group with separately continuous addition,
every compact set in an additive subgroup quotient is contained in the image of a compact set under
the quotient projection. -/]
theorem exists_isCompact_subset_image_mk {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [WeaklyLocallyCompactSpace G] {H : Subgroup G}
    {K : Set (G ⧸ H)} (hK : IsCompact K) :
    ∃ L : Set G, IsCompact L ∧ K ⊆ mk '' L := by
  have hKr : K ⊆ range (mk : G → G ⧸ H) := fun x _ ↦ mk_surjective x
  exact isOpenMap_coe.exists_isCompact_subset_image hK hKr

/-- If a subgroup quotient of a weakly locally compact group with separately continuous
multiplication is Hausdorff, every compact set in it is the image of a compact set under the
quotient projection. -/
@[to_additive /-- If an additive subgroup quotient of a weakly locally compact additive group with
separately continuous addition is Hausdorff, every compact set in it is the image of a compact set
under the quotient projection. -/]
theorem exists_isCompact_image_mk_eq {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [WeaklyLocallyCompactSpace G] {H : Subgroup G}
    [T2Space (G ⧸ H)] {K : Set (G ⧸ H)} (hK : IsCompact K) :
    ∃ L : Set G, IsCompact L ∧ mk '' L = K := by
  have hKc : IsClosed K := hK.isClosed
  have hKr : K ⊆ range (mk : G → G ⧸ H) := fun x _ ↦ mk_surjective x
  exact isOpenMap_coe.exists_isCompact_image_eq continuous_mk hK hKc hKr

/-- Let `H` be an open subgroup that contains the subgroup `N`. Only finitely many cosets of `H`
have their chosen representative in a given compact subset of `G ⧸ N`. -/
@[to_additive /-- Let `H` be an open additive subgroup that contains the additive subgroup `N`. Only
finitely many cosets of `H` have their chosen representative in a given compact subset of
`G ⧸ N`. -/]
theorem finite_setOf_mk_out_mem {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {N : Subgroup G} (H : OpenSubgroup G) (hN : N ≤ H)
    {C : Set (G ⧸ N)} (hC : IsCompact C) :
    {x : G ⧸ (H : Subgroup G) | (x.out : G ⧸ N) ∈ C}.Finite :=
  (hC.image (Subgroup.continuous_quotientMapOfLE hN)).finite_of_discrete.subset fun x hx ↦
    ⟨_, hx, by simp⟩

/-- In a compact group, the image of a closed subgroup in the quotient by a closed normal subgroup
is closed, because the projection is a closed map. -/
@[to_additive /-- In a compact additive group, the image of a closed additive subgroup in the
quotient by a closed additive subgroup is closed, because the projection is a closed map. -/]
instance isClosed_map_mk' {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (N : Subgroup G) [N.Normal] [IsClosed (N : Set G)] (M : Subgroup G)
    [IsClosed (M : Set G)] : IsClosed ((M.map (mk' N) : Subgroup (G ⧸ N)) : Set (G ⧸ N)) := by
  have hN : IsClosed (N : Set G) := inferInstance
  have hM : IsClosed (M : Set G) := inferInstance
  rw [Subgroup.coe_map]
  exact isClosedMap_coe hN.isCompact _ hM

end QuotientGroup

namespace QuotientTopGroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The kernel of the projection from a compact group onto the quotient by a closed normal subgroup
is compact. -/
@[to_additive QuotientTopAddGroup.compactSpace_ker_mk
/-- The kernel of the projection from a compact additive group onto the quotient by a
closed normal subgroup is compact. -/]
theorem compactSpace_ker_mk [CompactSpace G] {N : Subgroup G} [N.Normal]
    (hN : IsClosed (N : Set G)) : CompactSpace (mk N : G →* G ⧸ N).ker := by
  rw [ker_mk]
  exact isCompact_iff_compactSpace.1 hN.isCompact

end QuotientTopGroup

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G]

section ContinuousMul

variable [ContinuousMul G]

/-- **The projection between coset spaces with compact fibres is proper.** If `M ≤ H` and `H ⧸ M` is
compact, then `G ⧸ M → G ⧸ H` is proper. -/
theorem isProperMap_quotientMapOfLE {M H : Subgroup G} (h : M ≤ H)
    [CompactSpace (H ⧸ M.subgroupOf H)] : IsProperMap (quotientMapOfLE h) := by
  have hι := continuous_quotientSubgroupOfToQuotient M H
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨continuous_quotientMapOfLE h,
    fun C hC ↦ ?_, QuotientGroup.mk_surjective.forall.2 fun k ↦ ?_⟩
  · -- The preimage in `G` of the image of `C` is a projection along the compact space `H ⧸ M`.
    have hC' : IsClosed ((fun p : G × (H ⧸ M.subgroupOf H) ↦
        p.1 • quotientSubgroupOfToQuotient M H p.2) ⁻¹' C) :=
      hC.preimage (continuous_fst.smul (hι.comp continuous_snd))
    rw [← (QuotientGroup.isQuotientMap_mk H).isClosed_preimage, preimage_mk_image_quotientMapOfLE]
    convert isClosedMap_fst_of_compactSpace _ hC'
    ext k
    simp
  · convert isCompact_range (hι.const_smul k)
    ext c
    exact quotientMapOfLE_eq_mk_iff h

/-- **A subgroup which is compact modulo a closed subgroup is closed.** If `M ≤ H`, `M` is closed in
`G` and `H ⧸ M` is compact, then `H` is closed in `G`. -/
@[to_additive /-- **An additive subgroup which is compact modulo a closed additive subgroup is
closed.** If `M ≤ H`, `M` is closed in `G` and `H ⧸ M` is compact, then `H` is closed in `G`. -/]
theorem isClosed_of_le_of_compactSpace_quotient {M H : Subgroup G} (h : M ≤ H)
    (hM : IsClosed (M : Set G)) [CompactSpace (H ⧸ M.subgroupOf H)] : IsClosed (H : Set G) := by
  -- `H` is the projection of the closed set of all `(g, k M)` with `g * k ∈ M` along the compact
  -- space `H ⧸ M`. This direct argument translates to additive groups, which the one by
  -- `isProperMap_quotientMapOfLE` does not.
  have : ContinuousMul H := inferInstanceAs (ContinuousMul H.toSubmonoid)
  let π : G × H → G × (H ⧸ M.subgroupOf H) := Prod.map id QuotientGroup.mk
  have hπ : IsOpenQuotientMap π := .prodMap .id QuotientGroup.isOpenQuotientMap_mk
  let S : Set (G × H) := {p | p.1 * p.2 ∈ M}
  have hS : π ⁻¹' (π '' S) = S := by
    refine (Set.subset_preimage_image π S).antisymm' ?_
    rintro ⟨g, k⟩ ⟨⟨g', k'⟩, hk', hkk'⟩
    obtain ⟨rfl, hq⟩ := Prod.ext_iff.1 hkk'
    have hq' : (k' : G)⁻¹ * k ∈ M := mem_subgroupOf.1 (QuotientGroup.eq.1 hq)
    simpa [S, π, mul_assoc] using M.mul_mem hk' hq'
  have hc : IsClosed (π '' S) := by
    rw [← hπ.isQuotientMap.isClosed_preimage, hS]
    exact hM.preimage (continuous_fst.mul (continuous_subtypeVal.comp continuous_snd))
  convert isClosedMap_fst_of_compactSpace _ hc
  ext g
  simp only [SetLike.mem_coe, Set.mem_image, exists_exists_and_eq_and]
  refine ⟨fun hg ↦ ⟨(g, ⟨g, hg⟩⁻¹), by simp [S, M.one_mem], rfl⟩, ?_⟩
  rintro ⟨⟨g', k⟩, hk, rfl⟩
  exact (H.mul_mem_cancel_right k.property).1 (h hk)

/-- Let `H` be a subgroup of `G` that is compact modulo its intersection with a subgroup `N`. The
preimage in `G` of a compact subset of `G ⧸ H` has compact image in `G ⧸ N`. -/
theorem isCompact_image_mk_preimage_mk (N : Subgroup G) {H : Subgroup G}
    [CompactSpace (H ⧸ N.subgroupOf H)] {S : Set (G ⧸ H)} (hS : IsCompact S) :
    IsCompact ((QuotientGroup.mk : G → G ⧸ N) '' ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' S)) := by
  have : CompactSpace (H ⧸ (N ⊓ H).subgroupOf H) := by rwa [inf_subgroupOf_right]
  convert ((isProperMap_quotientMapOfLE (inf_le_right : N ⊓ H ≤ H)).isCompact_preimage hS).image
    (continuous_quotientMapOfLE (inf_le_left : N ⊓ H ≤ N))
  rw [← Set.image_preimage_eq (quotientMapOfLE _ ⁻¹' S) QuotientGroup.mk_surjective,
    Set.image_image]
  simp only [← Set.preimage_comp, Function.comp_def, quotientMapOfLE_apply_mk]

end ContinuousMul

variable [IsTopologicalGroup G]

/-- For a closed normal subgroup `V` and a compact subgroup `W` of a topological group `G`, the
quotient `W ⧸ V.subgroupOf W` is isomorphic, as a topological group, to the image `W.map (mk' V)`
of `W` in `G ⧸ V`. The underlying isomorphism is `Subgroup.quotientSubgroupOfMulEquivMap`. -/
noncomputable def quotientSubgroupOfEquivMapOfCompactSpace (V W : Subgroup G) [V.Normal]
    [IsClosed (V : Set G)] [CompactSpace W] :
    W ⧸ V.subgroupOf W ≃ₜ* W.map (QuotientGroup.mk' V) :=
  ContinuousMulEquiv.ofBijectiveOfCompact (quotientSubgroupOfMulEquivMap V W)
    (continuous_quotientSubgroupOfMulEquivMap V W) (quotientSubgroupOfMulEquivMap V W).bijective

/-- `quotientSubgroupOfEquivMapOfCompactSpace` sends the class of `w : W` to the class of `w` in
`G ⧸ V`. -/
@[simp]
theorem coe_quotientSubgroupOfEquivMapOfCompactSpace_mk (V W : Subgroup G) [V.Normal]
    [IsClosed (V : Set G)] [CompactSpace W] (w : W) :
    (quotientSubgroupOfEquivMapOfCompactSpace V W (w : W ⧸ V.subgroupOf W) : G ⧸ V) =
      ((w : G) : G ⧸ V) := by
  rw [quotientSubgroupOfEquivMapOfCompactSpace, ContinuousMulEquiv.coe_ofBijectiveOfCompact]
  exact coe_quotientSubgroupOfMulEquivMap_mk V W w

end Subgroup
