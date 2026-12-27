/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
public import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# Explicit continuous cohomology of a subgroup inside a larger subgroup

Let `N ≤ U` be subgroups of a topological group `G`, and let `M` be a topological `G`-module.
Mathlib writes `N.subgroupOf U` for `N` as a subgroup of `U`. A construction for the pair
`(U, N.subgroupOf U)` therefore has values in cohomology groups of `N.subgroupOf U` and, if `N` is
normal in `G`, of `U ⧸ N.subgroupOf U`. This file identifies them with the cohomology groups of `N`
and of the image of `U` in `G ⧸ N`.

## Main definitions

* `TauCeti.ContCohomology.h1SubgroupOfEquiv`: `H¹(N.subgroupOf U, M) ≃+ H¹(N, M)`.
* `TauCeti.ContCohomology.h2QuotientSubgroupOfEquiv`:
  `H²(U ⧸ N.subgroupOf U, M ^ (N.subgroupOf U)) ≃+ H²(U.map (mk' N), M ^ N)`, through the
  topological isomorphism `Subgroup.quotientSubgroupOfEquivMapOfLe` of the two groups.

## Main statements

* `TauCeti.ContCohomology.h1SubgroupOfEquiv_mk` and
  `TauCeti.ContCohomology.h2QuotientSubgroupOfEquiv_mk`: their values on the class of a cocycle.
* `TauCeti.ContCohomology.h1SubgroupOfEquiv_symm_mk` and
  `TauCeti.ContCohomology.h2QuotientSubgroupOfEquiv_symm_mk`: the values of the inverses.
-/

public section

namespace TauCeti.ContCohomology

open _root_.Subgroup (coe_quotientSubgroupOfEquivMapOfLe_mk quotientSubgroupOfEquivMapOfLe
  subgroupOfContinuousMulEquivOfLe)

universe uG uM

variable (G : Type uG) [Group G] [TopologicalSpace G]
  (M : Type uM) [AddCommGroup M] [TopologicalSpace M] [DistribMulAction G M]
  (N : Subgroup G) {U : Subgroup G} (hNU : N ≤ U)

section DegreeOne

variable [IsTopologicalAddGroup M] [ContinuousSMul G M]

/-- For `N ≤ U`, the first cohomology of `N`, seen as a subgroup of `U`, is the first cohomology
of `N`. -/
noncomputable def h1SubgroupOfEquiv : H1 (N.subgroupOf U) M ≃+ H1 N M :=
  explicitMap1Equiv (N.subgroupOf U) M N M (subgroupOfContinuousMulEquivOfLe hNU).symm
    (AddEquiv.refl M) (by exact continuous_id) (by exact continuous_id)
    fun n m => by simp [Subgroup.smul_def]

/-- `h1SubgroupOfEquiv` sends the class of a cocycle to the class of the same function on `N`. -/
@[simp]
theorem h1SubgroupOfEquiv_mk (c : Z1 (N.subgroupOf U) M) :
    h1SubgroupOfEquiv G M N hNU (c : H1 (N.subgroupOf U) M) =
      (cocyclesMap1 (N.subgroupOf U) M N M
        (subgroupOfContinuousMulEquivOfLe hNU).symm.toContinuousMonoidHom (AddMonoidHom.id M)
        continuous_id (fun n m => by simp [Subgroup.smul_def]) c : H1 N M) :=
  (explicitMap1Equiv_apply _ _ _ _ _ _ _ _ _ _).trans (explicitMap1_mk _ _ _ _ _ _ _ _ c)

/-- The inverse of `h1SubgroupOfEquiv` sends the class of a cocycle on `N` to the class of its
pullback to `N.subgroupOf U`. -/
@[simp]
theorem h1SubgroupOfEquiv_symm_mk (c : Z1 N M) :
    (h1SubgroupOfEquiv G M N hNU).symm (c : H1 N M) =
      (cocyclesMap1 N M (N.subgroupOf U) M
        (subgroupOfContinuousMulEquivOfLe hNU).toContinuousMonoidHom (AddMonoidHom.id M)
        continuous_id (fun n m => by simp [Subgroup.smul_def]) c : H1 (N.subgroupOf U) M) :=
  (explicitMap1Equiv_symm_apply _ _ _ _ _ _ _ _ _ _).trans (explicitMap1_mk _ _ _ _ _ _ _ _ c)

end DegreeOne

section DegreeTwo

variable [N.Normal]

omit [TopologicalSpace M] in
/-- The identification of the elements of `M` fixed by `N.subgroupOf U` with those fixed by `N`
respects the actions of `U ⧸ N.subgroupOf U` and of the image of `U` in `G ⧸ N`. -/
theorem addSubgroupCongr_subgroupOf_smul [SeparatelyContinuousMul G]
    (s : U.map (QuotientGroup.mk' N)) (m : FixedPoints.addSubgroup (N.subgroupOf U) M) :
    AddEquiv.addSubgroupCongr (fixedPoints_addSubgroup_subgroupOf M hNU)
        ((quotientSubgroupOfEquivMapOfLe hNU).symm s • m) =
      s • AddEquiv.addSubgroupCongr (fixedPoints_addSubgroup_subgroupOf M hNU) m := by
  obtain ⟨q, rfl⟩ := (quotientSubgroupOfEquivMapOfLe hNU).surjective s
  induction q using QuotientGroup.induction_on with | H a => ?_
  refine Subtype.ext ?_
  simp only [ContinuousMulEquiv.symm_apply_apply, Subgroup.smul_def,
    coe_quotientSubgroupOfEquivMapOfLe_mk, coe_quotient_smul_fixedPoints_addSubgroup,
    AddEquiv.addSubgroupCongr_apply, coe_smul_fixedPoints_addSubgroup]

variable [IsTopologicalGroup G] [IsTopologicalAddGroup M]
  [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]
  [ContinuousSMul (U ⧸ N.subgroupOf U) (FixedPoints.addSubgroup (N.subgroupOf U) M)]

/-- For `N ≤ U`, the second cohomology of `U ⧸ N.subgroupOf U` is the second cohomology of the image
of `U` in `G ⧸ N`, with values in the elements of `M` fixed by `N`. The groups are identified by
`Subgroup.quotientSubgroupOfEquivMapOfLe`. -/
noncomputable def h2QuotientSubgroupOfEquiv :
    H2 (U ⧸ N.subgroupOf U) (FixedPoints.addSubgroup (N.subgroupOf U) M) ≃+
      H2 (U.map (QuotientGroup.mk' N)) (FixedPoints.addSubgroup N M) :=
  explicitMap2Equiv _ _ _ _ (quotientSubgroupOfEquivMapOfLe hNU).symm
    (AddEquiv.addSubgroupCongr (fixedPoints_addSubgroup_subgroupOf M hNU))
    (by exact continuous_subtypeVal.subtype_mk _) (by exact continuous_subtypeVal.subtype_mk _)
    (addSubgroupCongr_subgroupOf_smul G M N hNU)

/-- `h2QuotientSubgroupOfEquiv` sends the class of a cocycle to the class of its pullback along
the inverse of `Subgroup.quotientSubgroupOfEquivMapOfLe`, with the same values in `M`. -/
@[simp]
theorem h2QuotientSubgroupOfEquiv_mk
    (z : Z2 (U ⧸ N.subgroupOf U) (FixedPoints.addSubgroup (N.subgroupOf U) M)) :
    h2QuotientSubgroupOfEquiv G M N hNU (z : H2 _ _) =
      (cocyclesMap2 (U ⧸ N.subgroupOf U) (FixedPoints.addSubgroup (N.subgroupOf U) M)
        (U.map (QuotientGroup.mk' N)) (FixedPoints.addSubgroup N M)
        (quotientSubgroupOfEquivMapOfLe hNU).symm.toContinuousMonoidHom
        (AddEquiv.addSubgroupCongr (fixedPoints_addSubgroup_subgroupOf M hNU)).toAddMonoidHom
        (by exact continuous_subtypeVal.subtype_mk _)
        (addSubgroupCongr_subgroupOf_smul G M N hNU) z : H2 _ _) :=
  (explicitMap2Equiv_apply _ _ _ _ _ _ _ _ _ _).trans (explicitMap2_mk _ _ _ _ _ _ _ _ z)

/-- The inverse of `h2QuotientSubgroupOfEquiv` sends the class of a cocycle to the class of its
pullback along `Subgroup.quotientSubgroupOfEquivMapOfLe`, with the same values in `M`. -/
@[simp]
theorem h2QuotientSubgroupOfEquiv_symm_mk
    (z : Z2 (U.map (QuotientGroup.mk' N)) (FixedPoints.addSubgroup N M)) :
    (h2QuotientSubgroupOfEquiv G M N hNU).symm (z : H2 _ _) =
      (cocyclesMap2 (U.map (QuotientGroup.mk' N)) (FixedPoints.addSubgroup N M)
        (U ⧸ N.subgroupOf U) (FixedPoints.addSubgroup (N.subgroupOf U) M)
        (quotientSubgroupOfEquivMapOfLe hNU).toContinuousMonoidHom
        (AddEquiv.addSubgroupCongr (fixedPoints_addSubgroup_subgroupOf M hNU)).symm.toAddMonoidHom
        (by exact continuous_subtypeVal.subtype_mk _)
        (AddEquiv.symm_map_smul_of_map_smul_of_rightInverse
          (AddEquiv.addSubgroupCongr (fixedPoints_addSubgroup_subgroupOf M hNU))
          (quotientSubgroupOfEquivMapOfLe hNU).symm (quotientSubgroupOfEquivMapOfLe hNU)
          (quotientSubgroupOfEquivMapOfLe hNU).symm_apply_apply
          (addSubgroupCongr_subgroupOf_smul G M N hNU)) z : H2 _ _) :=
  (explicitMap2Equiv_symm_apply _ _ _ _ _ _ _ _ _ _).trans (explicitMap2_mk _ _ _ _ _ _ _ _ z)

end DegreeTwo

end TauCeti.ContCohomology
