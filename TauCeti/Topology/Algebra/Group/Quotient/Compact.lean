/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Group.Quotient.SubgroupOf
import TauCeti.Topology.Compactness.LocallyCompact
import TauCeti.Topology.LocallyConstant.Compact

/-!
# Compact lifts along subgroup quotient maps

The open-map lifting lemmas give `QuotientGroup.exists_isCompact_subset_image_mk` for compact
subsets of coset spaces, and `QuotientGroup.exists_isCompact_image_mk_eq` gives exact compact lifts
when the coset space is Hausdorff. Conversely, if `C` is compact, every subset of `C * H` has
relatively compact image in `G ⧸ H` (`QuotientGroup.isCompact_closure_image_mk_of_subset_mul`).
These results have additive versions. If `K` is a compact open subgroup, a set has relatively
compact image in `G ⧸ H` exactly when it meets only finitely many double cosets `K g H`
(`QuotientGroup.isCompact_closure_image_mk_iff_finite`).

For subgroups `M ≤ H` with `H ⧸ M` compact, the projection `G ⧸ M → G ⧸ H` is proper
(`Subgroup.isProperMap_quotientMapOfLE`). So if `H` is compact modulo `H ⊓ N`, the preimage in `G`
of a compact subset of `G ⧸ H` has compact image in `G ⧸ N`
(`Subgroup.isCompact_image_mk_preimage_mk`).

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
open scoped Pointwise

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

/-- A subset of `C * H`, where `C` is compact and `H` is a subgroup, has relatively compact image in
`G ⧸ H`. -/
@[to_additive /-- A subset of `C + H`, where `C` is compact and `H` is an additive subgroup, has
relatively compact image in `G ⧸ H`. -/]
theorem isCompact_closure_image_mk_of_subset_mul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H : Subgroup G} {S C : Set G} (hC : IsCompact C)
    (hS : S ⊆ C * (H : Set G)) : IsCompact (closure ((mk : G → G ⧸ H) '' S)) := by
  refine (hC.image continuous_mk).closure_of_subset ?_
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨c, hc, h, hh, rfl⟩ := hS hg
  exact ⟨c, hc, (mk_mul_of_mem c hh).symm⟩

/-- **Relative compactness in a coset space by counting double cosets.** Let `K` be a compact open
subgroup and `H` a subgroup of `G`. The image of a set `S` in `G ⧸ H` is relatively compact if and
only if `S` meets only finitely many double cosets `K g H`. -/
theorem isCompact_closure_image_mk_iff_finite {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H : Subgroup G} (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    {S : Set G} :
    IsCompact (closure ((mk : G → G ⧸ H) '' S)) ↔
      (DoubleCoset.mk (K : Subgroup G) H '' S).Finite := by
  have : LocallyCompactSpace G := hK.locallyCompactSpace_of_mem_nhds_of_group K.mem_nhds_one
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨C, hC, hSC⟩ := exists_isCompact_subset_image_mk h
    have hloc : IsLocallyConstant (DoubleCoset.mk (K : Subgroup G) H) :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ by
        filter_upwards [(continuous_const.mul continuous_inv).continuousAt.preimage_mem_nhds
          (by simpa using K.mem_nhds_one : (K : Set G) ∈ nhds (x * x⁻¹))] with y hy
        exact DoubleCoset.eq.2 ⟨x * y⁻¹, hy, 1, H.one_mem, by simp⟩
    refine (hloc.finite_image_of_isCompact hC).subset ?_
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨c, hc, hcg⟩ := hSC (subset_closure (mem_image_of_mem _ hg))
    exact ⟨c, hc, DoubleCoset.eq.2 ⟨1, one_mem _, c⁻¹ * g, QuotientGroup.eq.1 hcg, by simp⟩⟩
  · -- `S` lies in `K R H`, where `R` is a finite set of representatives of the double cosets.
    refine isCompact_closure_image_mk_of_subset_mul
      (hK.mul (h.image Quotient.out).isCompact) fun g hg ↦ ?_
    obtain ⟨k, hk, n, hn, hkn⟩ := DoubleCoset.eq.1
      (DoubleCoset.out_eq' (DoubleCoset.mk (K : Subgroup G) H g))
    exact hkn ▸ mul_mem_mul (mul_mem_mul hk (mem_image_of_mem _ (mem_image_of_mem _ hg))) hn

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
