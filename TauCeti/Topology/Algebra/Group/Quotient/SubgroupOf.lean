/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The image of a compact subgroup in a quotient

For a normal subgroup `N` and a subgroup `H` of a group `G`, the composite `H → G → G ⧸ N` has
kernel `N.subgroupOf H` and image `H.map (mk' N)`, so it induces the group isomorphism
`Subgroup.quotientSubgroupOfMulEquivMap N H : H ⧸ N.subgroupOf H ≃* H.map (mk' N)`. When `G` is a
topological group, `N` is closed and `H` is compact, this is an isomorphism of topological groups:
it is a continuous bijection from the compact group `H ⧸ N.subgroupOf H` onto a subgroup of the
Hausdorff group `G ⧸ N`. Compactness of `H` cannot be dropped: for `G = ℝ`, `N = ℤ` and the
discrete subgroup `H = √2·ℤ`, the quotient `H ⧸ N.subgroupOf H ≅ H` is discrete while its image in
`ℝ ⧸ ℤ` is dense.
This identifies, for instance, a filtration of `H` passed to `H ⧸ N.subgroupOf H` with a filtration
of the image of `H` in `G ⧸ N`. The case of an open normal subgroup `N`, where both groups are
discrete and `H` need not be compact, is `Subgroup.quotientSubgroupOfEquivMap`.

## Main results

* `Subgroup.continuous_quotientSubgroupOfMulEquivMap`: the group isomorphism is continuous, for any
  topology on `G`.

## Main definitions

* `Subgroup.quotientSubgroupOfEquivMapOfCompactSpace`: the isomorphism of topological groups
  `H ⧸ N.subgroupOf H ≃ₜ* H.map (mk' N)` for `N` closed normal and `H` compact.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] (N H : Subgroup G) [N.Normal]

/-- The isomorphism `H ⧸ N.subgroupOf H ≃* H.map (mk' N)` is continuous, for the quotient topology
on the source and the subspace topology on the target. -/
theorem continuous_quotientSubgroupOfMulEquivMap :
    Continuous (quotientSubgroupOfMulEquivMap N H) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr <| continuous_induced_rng.2 <|
    (QuotientGroup.continuous_mk.comp continuous_subtypeVal).congr fun h ↦
      (coe_quotientSubgroupOfMulEquivMap_mk N H h).symm

variable [IsTopologicalGroup G] [IsClosed (N : Set G)] [CompactSpace H]

/-- For a closed normal subgroup `N` and a compact subgroup `H` of a topological group `G`, the
quotient `H ⧸ N.subgroupOf H` is isomorphic, as a topological group, to the image `H.map (mk' N)`
of `H` in `G ⧸ N`. This is `Subgroup.quotientSubgroupOfMulEquivMap`, a continuous bijection from a
compact group onto a Hausdorff one. -/
noncomputable def quotientSubgroupOfEquivMapOfCompactSpace :
    H ⧸ N.subgroupOf H ≃ₜ* H.map (QuotientGroup.mk' N) where
  toMulEquiv := quotientSubgroupOfMulEquivMap N H
  continuous_toFun := continuous_quotientSubgroupOfMulEquivMap N H
  continuous_invFun :=
    (continuous_quotientSubgroupOfMulEquivMap N H).homeoOfEquivCompactToT2.symm.continuous

/-- `quotientSubgroupOfEquivMapOfCompactSpace` is `quotientSubgroupOfMulEquivMap` as a group
isomorphism. -/
@[simp]
theorem toMulEquiv_quotientSubgroupOfEquivMapOfCompactSpace :
    (quotientSubgroupOfEquivMapOfCompactSpace N H :
      H ⧸ N.subgroupOf H ≃* H.map (QuotientGroup.mk' N)) = quotientSubgroupOfMulEquivMap N H :=
  (rfl)

/-- `quotientSubgroupOfEquivMapOfCompactSpace` sends the class of `h : H` to the class of `h` in
`G ⧸ N`. -/
@[simp]
theorem coe_quotientSubgroupOfEquivMapOfCompactSpace_mk (h : H) :
    ((quotientSubgroupOfEquivMapOfCompactSpace N H (h : H ⧸ N.subgroupOf H) :
      H.map (QuotientGroup.mk' N)) : G ⧸ N) = ((h : G) : G ⧸ N) :=
  (congrArg Subtype.val <| DFunLike.congr_fun
    (toMulEquiv_quotientSubgroupOfEquivMapOfCompactSpace N H) (h : H ⧸ N.subgroupOf H)).trans
      (coe_quotientSubgroupOfMulEquivMap_mk N H h)

end Subgroup
