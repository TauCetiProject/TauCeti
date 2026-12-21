/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.Topology.Compactness.LocallyCompact

/-!
# Compact lifts along subgroup quotient maps

The open-map lifting lemmas give `QuotientGroup.exists_isCompact_subset_image_mk` for compact
subsets of coset spaces, and `QuotientGroup.exists_isCompact_image_mk_eq` gives exact compact
lifts when the coset space is Hausdorff. Both results have additive versions.

In a compact group the projection to the quotient by a closed normal subgroup is a closed map, so
the image of a closed subgroup is closed (`QuotientGroup.isClosed_map_mk'`).

For a closed normal subgroup `V` and a compact subgroup `W`, the algebraic isomorphism
`W ⧸ V.subgroupOf W ≃* W.map (mk' V)` of `Subgroup.quotientSubgroupOfMulEquivMap` is an isomorphism
of topological groups (`Subgroup.quotientSubgroupOfEquivMapOfCompactSpace`): it is continuous
(`Subgroup.continuous_quotientSubgroupOfMulEquivMap`), and a continuous bijection from a compact
space to a Hausdorff one is a homeomorphism. This is the compact counterpart of
`Subgroup.quotientSubgroupOfEquivMap`, which treats an open `V`.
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

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The isomorphism `W ⧸ V.subgroupOf W ≃* W.map (mk' V)` is continuous for the quotient topology
on the source and the subspace topology on the target. -/
theorem continuous_quotientSubgroupOfMulEquivMap (V W : Subgroup G) [V.Normal] :
    Continuous (quotientSubgroupOfMulEquivMap V W) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr <| continuous_induced_rng.2 <|
    (QuotientGroup.continuous_mk.comp continuous_subtypeVal).congr fun w ↦
      (coe_quotientSubgroupOfMulEquivMap_mk V W w).symm

variable [IsTopologicalGroup G]

/-- For a closed normal subgroup `V` and a compact subgroup `W` of a topological group `G`, the
quotient `W ⧸ V.subgroupOf W` is isomorphic, as a topological group, to the image `W.map (mk' V)`
of `W` in `G ⧸ V`. The underlying isomorphism is `Subgroup.quotientSubgroupOfMulEquivMap`. -/
noncomputable def quotientSubgroupOfEquivMapOfCompactSpace (V W : Subgroup G) [V.Normal]
    [IsClosed (V : Set G)] [CompactSpace W] :
    W ⧸ V.subgroupOf W ≃ₜ* W.map (QuotientGroup.mk' V) :=
  { quotientSubgroupOfMulEquivMap V W with
    continuous_toFun := continuous_quotientSubgroupOfMulEquivMap V W
    -- A continuous bijection from the compact quotient to the Hausdorff image is a homeomorphism.
    continuous_invFun := ((continuous_quotientSubgroupOfMulEquivMap V W).homeoOfEquivCompactToT2
      (f := (quotientSubgroupOfMulEquivMap V W).toEquiv)).symm.continuous }

/-- `quotientSubgroupOfEquivMapOfCompactSpace` sends the class of `w : W` to the class of `w` in
`G ⧸ V`. -/
@[simp]
theorem coe_quotientSubgroupOfEquivMapOfCompactSpace_mk (V W : Subgroup G) [V.Normal]
    [IsClosed (V : Set G)] [CompactSpace W] (w : W) :
    (quotientSubgroupOfEquivMapOfCompactSpace V W (w : W ⧸ V.subgroupOf W) : G ⧸ V) =
      ((w : G) : G ⧸ V) :=
  coe_quotientSubgroupOfMulEquivMap_mk V W w

end Subgroup
