/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic

import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Inflation and restriction against Mathlib's `groupCohomology`

Let `N` be a normal subgroup of a discrete group `G` and `M` a `G`-module, and write
`A = Rep.ofDistribMulAction ℤ G M`. Mathlib's inflation-restriction sequence
`groupCohomology.HInfRes A N n` runs

```text
Hⁿ(G ⧸ N, A.quotientToInvariants N) → Hⁿ(G, A) → Hⁿ(N, Rep.res N.subtype A)
```

and the explicit five-term sequence of `TauCeti.ContCohomology` runs
`Hⁿ(G ⧸ N, M ^ N) → Hⁿ(G, M) → Hⁿ(N, M)` for `n = 1, 2`. The coefficients `M ^ N` of the explicit
quotient cohomology are `FixedPoints.addSubgroup N M`, while Mathlib's are the invariants of the
restriction of `A` to `N` with the representation `Representation.quotientToInvariants`; both are
the same elements of `M` (`TauCeti.ContCohomology.fixedPointsAddEquivQuotientToInvariants`). Along
this identification, `explicitH1AddEquivGroupCohomology` and `explicitH2AddEquivGroupCohomology`
identify the explicit cohomology of `G ⧸ N` with Mathlib's
(`TauCeti.ContCohomology.explicitH1QuotientIsoGroupCohomology`,
`TauCeti.ContCohomology.explicitH2QuotientIsoGroupCohomology`), and the comparisons carry explicit
inflation `explicitInfl1`, `explicitInfl2` to Mathlib's `(HInfRes A N n).f`. Restriction is
compared, for any subgroups matched along a compatible pair, by
`TauCeti.ContCohomology.explicitH1AddEquivGroupCohomology_explicitRes1` and
`TauCeti.ContCohomology.explicitH2AddEquivGroupCohomology_explicitRes2`.

## Main definitions

* `TauCeti.ContCohomology.fixedPointsAddEquivQuotientToInvariants`: `M ^ N` as the carrier of
  `A.quotientToInvariants N`.
* `TauCeti.ContCohomology.explicitH1QuotientIsoGroupCohomology` and
  `TauCeti.ContCohomology.explicitH2QuotientIsoGroupCohomology`: the explicit `Hⁿ(G ⧸ N, M ^ N)`
  is Mathlib's `Hⁿ(G ⧸ N, A.quotientToInvariants N)`.

## Main results

* `TauCeti.ContCohomology.explicitH1IsoGroupCohomology_explicitInfl1` and
  `TauCeti.ContCohomology.explicitH2IsoGroupCohomology_explicitInfl2`: the comparisons carry
  explicit inflation to Mathlib's inflation.
-/

public section

open CategoryTheory groupCohomology

namespace TauCeti.ContCohomology

variable (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G]
  (M : Type) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] (N : Subgroup G) [N.Normal]

omit [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousSMul G M] in
/-- **`M ^ N` is the carrier of `A.quotientToInvariants N`**: the invariants of `M` under `N`, as
an additive subgroup or as Mathlib's invariant submodule of the restricted representation, are
the same elements of `M`. -/
def fixedPointsAddEquivQuotientToInvariants :
    FixedPoints.addSubgroup N M ≃+ (Rep.ofDistribMulAction ℤ G M).quotientToInvariants N where
  toFun m := ⟨m.val, fun s => m.property s⟩
  invFun m := ⟨m.val, fun s => m.property s⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

omit [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousSMul G M] in
/-- `fixedPointsAddEquivQuotientToInvariants` is the identity on underlying elements. -/
@[simp]
theorem fixedPointsAddEquivQuotientToInvariants_val (m : FixedPoints.addSubgroup N M) :
    (fixedPointsAddEquivQuotientToInvariants G M N m).val = m.val := (rfl)

omit [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousSMul G M] in
/-- The inverse of `fixedPointsAddEquivQuotientToInvariants` is the identity on underlying
elements. -/
@[simp]
theorem fixedPointsAddEquivQuotientToInvariants_symm_val
    (m : (Rep.ofDistribMulAction ℤ G M).quotientToInvariants N) :
    ((fixedPointsAddEquivQuotientToInvariants G M N).symm m).val = m.val := (rfl)

omit [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousSMul G M] in
/-- The identification intertwines the actions of `G ⧸ N`. -/
theorem fixedPointsAddEquivQuotientToInvariants_smul (q : G ⧸ N)
    (m : FixedPoints.addSubgroup N M) :
    fixedPointsAddEquivQuotientToInvariants G M N (q • m) =
      ((Rep.ofDistribMulAction ℤ G M).quotientToInvariants N).ρ q
        (fixedPointsAddEquivQuotientToInvariants G M N m) := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    -- Both sides are `g • m` in `M`: the `G ⧸ N`-action on `FixedPoints.addSubgroup N M` at the
    -- class of `g` is `g •` (`coe_quotient_smul_fixedPoints_addSubgroup`), and
    -- `Representation.ofQuotient` at that class is the action of `g` on the subrepresentation of
    -- `Rep.ofDistribMulAction`, whose action is `g •` on `M` by definition. The last two actions
    -- are equal only up to unfolding, so `simp` cannot close the goal.
    exact Subtype.ext rfl

omit [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousSMul G M] in
/-- Mathlib's inclusion `quotientToInvariants_lift` of the invariants into `M` sends
`fixedPointsAddEquivQuotientToInvariants m` to the underlying element of `m`. -/
theorem quotientToInvariants_lift_fixedPointsAddEquivQuotientToInvariants
    (m : FixedPoints.addSubgroup N M) :
    (Rep.ofDistribMulAction ℤ G M).ρ.quotientToInvariants_lift N
      (fixedPointsAddEquivQuotientToInvariants G M N m) = m.val :=
  -- `quotientToInvariants_lift` is `Submodule.subtype`, and the equivalence keeps the element.
  (rfl)

attribute [local instance] TauCeti.continuousSMul_quotient_fixedPoints_of_discreteTopology

/-- **Explicit `H¹(G ⧸ N, M ^ N)` is Mathlib's `H¹(G ⧸ N, A.quotientToInvariants N)`**, along
`fixedPointsAddEquivQuotientToInvariants`. -/
noncomputable def explicitH1QuotientIsoGroupCohomology :
    H1 (G ⧸ N) (FixedPoints.addSubgroup N M) ≃+
      groupCohomology ((Rep.ofDistribMulAction ℤ G M).quotientToInvariants N) 1 :=
  explicitH1AddEquivGroupCohomology (.refl (G ⧸ N)) (fixedPointsAddEquivQuotientToInvariants G M N)
    (fixedPointsAddEquivQuotientToInvariants_smul G M N)

/-- **Explicit `H²(G ⧸ N, M ^ N)` is Mathlib's `H²(G ⧸ N, A.quotientToInvariants N)`**, along
`fixedPointsAddEquivQuotientToInvariants`. -/
noncomputable def explicitH2QuotientIsoGroupCohomology :
    H2 (G ⧸ N) (FixedPoints.addSubgroup N M) ≃+
      groupCohomology ((Rep.ofDistribMulAction ℤ G M).quotientToInvariants N) 2 :=
  explicitH2AddEquivGroupCohomology (.refl (G ⧸ N)) (fixedPointsAddEquivQuotientToInvariants G M N)
    (fixedPointsAddEquivQuotientToInvariants_smul G M N)

/-- `explicitH1QuotientIsoGroupCohomology` is the compatible-pair comparison along the identity of
`G ⧸ N` and `fixedPointsAddEquivQuotientToInvariants`. -/
theorem explicitH1QuotientIsoGroupCohomology_def :
    explicitH1QuotientIsoGroupCohomology G M N =
      explicitH1AddEquivGroupCohomology (.refl (G ⧸ N))
        (fixedPointsAddEquivQuotientToInvariants G M N)
        (fixedPointsAddEquivQuotientToInvariants_smul G M N) := (rfl)

/-- `explicitH2QuotientIsoGroupCohomology` is the compatible-pair comparison along the identity of
`G ⧸ N` and `fixedPointsAddEquivQuotientToInvariants`. -/
theorem explicitH2QuotientIsoGroupCohomology_def :
    explicitH2QuotientIsoGroupCohomology G M N =
      explicitH2AddEquivGroupCohomology (.refl (G ⧸ N))
        (fixedPointsAddEquivQuotientToInvariants G M N)
        (fixedPointsAddEquivQuotientToInvariants_smul G M N) := (rfl)

/-- `explicitH1QuotientIsoGroupCohomology` sends the class of a cocycle `z` to the class of
`z` read in the invariants. -/
theorem explicitH1QuotientIsoGroupCohomology_mk (z : Z1 (G ⧸ N) (FixedPoints.addSubgroup N M))
    (c : cocycles₁ ((Rep.ofDistribMulAction ℤ G M).quotientToInvariants N))
    (hc : ∀ q, c q = fixedPointsAddEquivQuotientToInvariants G M N ((z : G ⧸ N → _) q)) :
    explicitH1QuotientIsoGroupCohomology G M N (z : H1 (G ⧸ N) (FixedPoints.addSubgroup N M)) =
      H1π _ c :=
  explicitH1AddEquivGroupCohomology_mk (.refl (G ⧸ N))
    (fixedPointsAddEquivQuotientToInvariants G M N)
    (fixedPointsAddEquivQuotientToInvariants_smul G M N) z c hc

/-- `explicitH2QuotientIsoGroupCohomology` sends the class of a cocycle `z` to the class of
`z` read in the invariants. -/
theorem explicitH2QuotientIsoGroupCohomology_mk (z : Z2 (G ⧸ N) (FixedPoints.addSubgroup N M))
    (c : cocycles₂ ((Rep.ofDistribMulAction ℤ G M).quotientToInvariants N))
    (hc : ∀ q, c q = fixedPointsAddEquivQuotientToInvariants G M N
      ((z : (G ⧸ N) × (G ⧸ N) → _) (q.1, q.2))) :
    explicitH2QuotientIsoGroupCohomology G M N (z : H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) =
      H2π _ c :=
  explicitH2AddEquivGroupCohomology_mk (.refl (G ⧸ N))
    (fixedPointsAddEquivQuotientToInvariants G M N)
    (fixedPointsAddEquivQuotientToInvariants_smul G M N) z c hc

/-- **Explicit inflation in degree one is Mathlib's inflation**: the comparisons carry
`explicitInfl1` to `(groupCohomology.HInfRes A N 1).f`. -/
theorem explicitH1IsoGroupCohomology_explicitInfl1
    (x : H1 (G ⧸ N) (FixedPoints.addSubgroup N M)) :
    explicitH1IsoGroupCohomology G M (explicitInfl1 G M N x) =
      (HInfRes (Rep.ofDistribMulAction ℤ G M) N 1).f
        (explicitH1QuotientIsoGroupCohomology G M N x) := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    let c : cocycles₁ ((Rep.ofDistribMulAction ℤ G M).quotientToInvariants N) :=
      ⟨fun q ↦ fixedPointsAddEquivQuotientToInvariants G M N ((z : G ⧸ N → _) q),
        (mem_cocycles₁_iff _).2 fun g h ↦ by
          rw [(mem_Z1_iff.1 z.property).2 g h, map_add,
            fixedPointsAddEquivQuotientToInvariants_smul]⟩
    rw [explicitH1QuotientIsoGroupCohomology_mk G M N z c (fun _ ↦ rfl), HInfRes_f,
      H1π_comp_map_apply, explicitInfl1_mk, explicitH1IsoGroupCohomology_mk]
    refine congrArg _ (cocycles₁_ext fun g ↦ ?_)
    rw [TauCeti.groupCohomology.mapCocycles₁_apply, Z1AddEquivCocycles₁_coe, cocyclesMap1_apply]
    simp only [Subgroup.quotientMkContinuousMonoidHom_apply, AddSubgroup.subtype_apply,
      Rep.res_obj_ρ, ConcreteCategory.hom_ofHom, QuotientGroup.mk'_apply]
    exact (quotientToInvariants_lift_fixedPointsAddEquivQuotientToInvariants G M N _).symm

/-- **Explicit inflation in degree two is Mathlib's inflation**: the comparisons carry
`explicitInfl2` to `(groupCohomology.HInfRes A N 2).f`. -/
theorem explicitH2IsoGroupCohomology_explicitInfl2
    (x : H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) :
    explicitH2IsoGroupCohomology G M (explicitInfl2 G M N x) =
      (HInfRes (Rep.ofDistribMulAction ℤ G M) N 2).f
        (explicitH2QuotientIsoGroupCohomology G M N x) := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    let c : cocycles₂ ((Rep.ofDistribMulAction ℤ G M).quotientToInvariants N) :=
      ⟨_, (mem_cocycles₂_iff_of_equiv (.refl (G ⧸ N))
        (fixedPointsAddEquivQuotientToInvariants G M N)
        (fixedPointsAddEquivQuotientToInvariants_smul G M N) z).2 (mem_Z2_iff.1 z.property).2⟩
    rw [explicitH2QuotientIsoGroupCohomology_mk G M N z c (fun _ ↦ rfl), HInfRes_f,
      H2π_comp_map_apply, explicitInfl2_mk, explicitH2IsoGroupCohomology_mk]
    refine congrArg _ (cocycles₂_ext fun g h ↦ ?_)
    rw [TauCeti.groupCohomology.mapCocycles₂_apply, Z2AddEquivCocycles₂_coe, cocyclesMap2_apply]
    simp only [Subgroup.quotientMkContinuousMonoidHom_apply, AddSubgroup.subtype_apply,
      Rep.res_obj_ρ, ConcreteCategory.hom_ofHom, QuotientGroup.mk'_apply]
    exact (quotientToInvariants_lift_fixedPointsAddEquivQuotientToInvariants G M N _).symm

end TauCeti.ContCohomology
