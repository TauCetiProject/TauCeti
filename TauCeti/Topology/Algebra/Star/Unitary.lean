/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Star.Unitary
public import TauCeti.Algebra.Star.Unitary.Basic

/-!
# The unitary subgroup of units

Mathlib's `isClosed_unitary` says that the unitary elements of a topological star monoid `M` are
a closed subset of `M`.  This file transfers that to the group of units: `unitarySubgroup Mˣ`,
the unitary elements of `Mˣ` packaged as a subgroup, is closed in `Mˣ`.  It also shows that
`unitarySubgroup Mˣ` is compact exactly when `unitary M` is.

Closedness is immediate once Mathlib's `Units.unitary_eq` exhibits the subgroup as the
preimage of `unitary M` under `Units.val`, which is continuous.  No hypothesis beyond the ones
`isClosed_unitary` already needs is required.

Compactness does not follow from the preimage description.  Instead, the subgroup is the image
of `unitary M` under `Unitary.toUnits`, which is continuous into `Mˣ` because the star operation
is continuous; this needs only `ContinuousStar M`, and no `T1Space` or `ContinuousMul`.  The
converse holds because `unitary M` is the image of the subgroup under the continuous `Units.val`.

The canonical group isomorphism between `unitarySubgroup Mˣ` and `unitary M` is an isomorphism
of topological groups. It needs only `ContinuousStar M` beyond a topological star monoid, with no
separation or continuity-of-multiplication assumption.

This is the closedness hypothesis that the Lie algebra of a closed subgroup of `Mˣ` is computed
from; see `TauCeti/Geometry/Lie/Subgroup/Unitary/Basic.lean`.

## Main results

* `TauCeti.unitarySubgroupUnitsContinuousMulEquiv`: the unitary subgroup of the units is
  isomorphic, as a topological group, to the unitary elements;
  `TauCeti.unitarySubgroupUnitsContinuousMulEquiv_apply` and
  `TauCeti.unitarySubgroupUnitsContinuousMulEquiv_symm_apply` identify its maps.
* `TauCeti.continuous_unitaryEquivOfEq`, `TauCeti.continuous_unitaryEquivOfEq_symm`: continuity.
* `Unitary.continuous_toUnits`: the unitary-to-units homomorphism is continuous.
* `TauCeti.mem_unitary_units_iff`: a unit is unitary exactly when its underlying element is.
* `TauCeti.isClosed_unitarySubgroup_units`: the unitary subgroup of `Mˣ` is closed.
* `TauCeti.isCompact_unitarySubgroup_units_iff`: the unitary subgroup of `Mˣ` is compact exactly
  when `unitary M` is.
* `TauCeti.isCompact_inf_unitarySubgroup_units_of_isClosed`: the unitary elements of a closed
  subgroup of `Mˣ` form a compact subgroup of `Mˣ` when `unitary M` is compact.
* `TauCeti.continuous_starInv`: the automorphism `g ↦ (star g)⁻¹` of a topological star group is
  continuous.
* `Subgroup.isClosed_unitaryPart`: the unitary part of a closed subgroup of `Mˣ` is closed in
  `unitary M`.
* `Subgroup.isCompact_unitaryPart`: the unitary part of a closed subgroup of `Mˣ` is compact when
  `unitary M` is.
* `Subgroup.unitarySubgroupSubgroupOfContinuousMulEquiv`: the unitary elements of a subgroup `H`
  of `Mˣ`, a subgroup of `H`, are isomorphic as topological groups to the unitary part of `H`.
-/

public section

namespace Unitary

/-- The homomorphism from unitary elements to units is continuous. -/
@[fun_prop]
theorem continuous_toUnits {M : Type*} [Monoid M] [StarMul M] [TopologicalSpace M]
    [ContinuousStar M] : Continuous (toUnits : unitary M → Mˣ) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · simpa only [Function.comp_def, val_toUnits_apply] using
      (continuous_subtypeVal : Continuous fun u : unitary M ↦ (u : M))
  · refine continuous_subtypeVal.star.congr fun u ↦ ?_
    simp only [← map_inv, val_toUnits_apply, ← star_eq_inv, coe_star, Pi.star_apply]

end Unitary

namespace TauCeti

/-- The unitary subgroup of the units is isomorphic, as a topological group, to the unitary
elements of the monoid. -/
def unitarySubgroupUnitsContinuousMulEquiv (M : Type*) [Monoid M] [StarMul M]
    [TopologicalSpace M] [ContinuousStar M] : unitarySubgroup Mˣ ≃ₜ* unitary M := by
  have hc : Continuous (unitarySubgroupUnitsEquiv : unitarySubgroup Mˣ → unitary M) := by
    apply continuous_induced_rng.mpr
    simpa only [Function.comp_def, unitarySubgroupUnitsEquiv_apply_coe] using
      (Units.continuous_val.comp (continuous_subtypeVal (X := Mˣ)))
  have hc' : Continuous (unitarySubgroupUnitsEquiv.symm : unitary M → unitarySubgroup Mˣ) := by
    apply continuous_induced_rng.mpr
    simpa only [Function.comp_def, coe_unitarySubgroupUnitsEquiv_symm_apply] using
      (Unitary.continuous_toUnits (M := M))
  exact
    { toMulEquiv := unitarySubgroupUnitsEquiv
      continuous_toFun := hc
      continuous_invFun := hc' }

/-- The unitary topological group isomorphism agrees with the canonical group isomorphism. -/
@[simp]
theorem unitarySubgroupUnitsContinuousMulEquiv_apply {M : Type*} [Monoid M] [StarMul M]
    [TopologicalSpace M] [ContinuousStar M] (u : unitarySubgroup Mˣ) :
    unitarySubgroupUnitsContinuousMulEquiv M u = unitarySubgroupUnitsEquiv u := by
  rfl

/-- The inverse unitary topological group isomorphism agrees with the inverse group
isomorphism. -/
@[simp]
theorem unitarySubgroupUnitsContinuousMulEquiv_symm_apply {M : Type*} [Monoid M] [StarMul M]
    [TopologicalSpace M] [ContinuousStar M] (u : unitary M) :
    (unitarySubgroupUnitsContinuousMulEquiv M).symm u = unitarySubgroupUnitsEquiv.symm u := by
  rfl

/-- The identification `TauCeti.unitaryEquivOfEq` of `H` with `unitary M` is continuous. -/
theorem continuous_unitaryEquivOfEq {M : Type*} [Monoid M] [StarMul M] [TopologicalSpace M]
    {H : Subgroup Mˣ} (h : H = unitarySubgroup Mˣ) : Continuous (unitaryEquivOfEq h) := by
  simp only [continuous_induced_rng, Function.comp_def, coe_unitaryEquivOfEq]; fun_prop

/-- The inverse of `TauCeti.unitaryEquivOfEq`, from `unitary M` onto `H`, is continuous. -/
theorem continuous_unitaryEquivOfEq_symm {M : Type*} [Monoid M] [StarMul M] [TopologicalSpace M]
    [ContinuousStar M] {H : Subgroup Mˣ} (h : H = unitarySubgroup Mˣ) :
    Continuous (unitaryEquivOfEq h).symm := by
  subst h
  exact (unitarySubgroupUnitsContinuousMulEquiv M).symm.continuous.congr fun _ ↦ by ext; simp

/-- A unit of a star monoid is unitary exactly when its underlying element is unitary. -/
@[simp]
theorem mem_unitary_units_iff {M : Type*} [Monoid M] [StarMul M] {g : Mˣ} :
    g ∈ unitary Mˣ ↔ (g : M) ∈ unitary M := by
  simp [Units.unitary_eq]

variable (M : Type*) [Monoid M] [StarMul M] [TopologicalSpace M] [T1Space M] [ContinuousStar M]
  [ContinuousMul M]

/-- **The unitary subgroup of the units of a topological star monoid is closed.**  It is the
preimage of the closed set `unitary M` under the continuous coercion `Units.val`. -/
theorem isClosed_unitarySubgroup_units :
    IsClosed ((unitarySubgroup Mˣ : Subgroup Mˣ) : Set Mˣ) := by
  convert isClosed_unitary.preimage (Units.continuous_val (M := M)) using 1
  exact Set.ext fun _ ↦ mem_unitary_units_iff

/-- **The unitary subgroup of the units of a topological star monoid is compact exactly when
`unitary M` is.**  It is the image of `unitary M` under the continuous map sending a unitary
element to the unit it defines, and `unitary M` is in turn its image under `Units.val`. -/
theorem isCompact_unitarySubgroup_units_iff {M : Type*} [Monoid M] [StarMul M]
    [TopologicalSpace M] [ContinuousStar M] :
    IsCompact ((unitarySubgroup Mˣ : Subgroup Mˣ) : Set Mˣ) ↔ IsCompact (unitary M : Set M) := by
  have hrange : ((unitarySubgroup Mˣ : Subgroup Mˣ) : Set Mˣ) =
      Set.range fun U : unitary M ↦ Unitary.toUnits U := by
    ext g
    refine ⟨fun hg ↦ ⟨⟨g, mem_unitary_units_iff.mp hg⟩, Units.ext rfl⟩, ?_⟩
    rintro ⟨U, rfl⟩
    exact mem_unitary_units_iff.mpr U.property
  rw [hrange]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [← Set.range_comp, Function.comp_def] using h.image Units.continuous_val
  · have : CompactSpace (unitary M) := isCompact_iff_compactSpace.mp h
    exact isCompact_range Unitary.continuous_toUnits

/-- The unitary elements of a closed subgroup of the units of a topological star monoid with compact
unitary elements form a compact subgroup. For the same group as a subgroup of `unitary M`, see
`Subgroup.isCompact_unitaryPart`. -/
theorem isCompact_inf_unitarySubgroup_units_of_isClosed {M : Type*} [Monoid M] [StarMul M]
    [TopologicalSpace M] [ContinuousStar M] (hU : IsCompact (unitary M : Set M)) {G : Subgroup Mˣ}
    (hG : IsClosed (G : Set Mˣ)) :
    IsCompact ((G ⊓ unitarySubgroup Mˣ : Subgroup Mˣ) : Set Mˣ) :=
  (isCompact_unitarySubgroup_units_iff.2 hU).inter_left hG

/-- The automorphism `g ↦ (star g)⁻¹` of a topological star group is continuous. -/
theorem continuous_starInv {G : Type*} [Group G] [StarMul G] [TopologicalSpace G]
    [ContinuousStar G] [ContinuousInv G] : Continuous (starInv G) := by
  rw [funext starInv_apply]
  fun_prop

end TauCeti

namespace Subgroup

/-- The unitary part of a closed subgroup `H` of the units of a topological star monoid is closed
in `unitary M`: it is the preimage of `H` under the continuous map `Unitary.toUnits`. -/
theorem isClosed_unitaryPart {M : Type*} [Monoid M] [StarMul M] [TopologicalSpace M]
    [ContinuousStar M] {H : Subgroup Mˣ} (hH : IsClosed (H : Set Mˣ)) :
    IsClosed (H.unitaryPart : Set (unitary M)) := by
  rw [coe_unitaryPart]
  exact hH.preimage Unitary.continuous_toUnits

/-- The unitary part of a closed subgroup `H` of the units of a topological star monoid with
compact unitary elements is compact. For a closed subgroup `H` of `GL n 𝕜` this is the compact
factor `K_H` of its Cartan decomposition. -/
theorem isCompact_unitaryPart {M : Type*} [Monoid M] [StarMul M] [TopologicalSpace M]
    [ContinuousStar M] [CompactSpace (unitary M)] {H : Subgroup Mˣ}
    (hH : IsClosed (H : Set Mˣ)) : IsCompact (H.unitaryPart : Set (unitary M)) :=
  (isClosed_unitaryPart hH).isCompact

/-- `Subgroup.unitarySubgroupSubgroupOfEquiv` as an isomorphism of topological groups: the unitary
elements of a subgroup `H` of the units of a topological star monoid, a subgroup of `H`, are
isomorphic as topological groups to the unitary part of `H`, keeping the underlying elements. -/
def unitarySubgroupSubgroupOfContinuousMulEquiv {M : Type*} [Monoid M] [StarMul M]
    [TopologicalSpace M] [ContinuousStar M] (H : Subgroup Mˣ) :
    (unitarySubgroup Mˣ).subgroupOf H ≃ₜ* H.unitaryPart where
  toMulEquiv := H.unitarySubgroupSubgroupOfEquiv
  continuous_toFun := by
    refine continuous_induced_rng.2 (continuous_induced_rng.2 ?_)
    simpa [Function.comp_def] using
      Units.continuous_val.comp (continuous_subtypeVal.comp (continuous_subtypeVal (X := H)))
  continuous_invFun := by
    refine continuous_induced_rng.2 (continuous_induced_rng.2 ?_)
    simpa [Function.comp_def] using Unitary.continuous_toUnits.comp continuous_subtypeVal

/-- The topological isomorphism `unitarySubgroupSubgroupOfContinuousMulEquiv` agrees with the
group isomorphism `unitarySubgroupSubgroupOfEquiv`. -/
@[simp]
theorem unitarySubgroupSubgroupOfContinuousMulEquiv_apply {M : Type*} [Monoid M] [StarMul M]
    [TopologicalSpace M] [ContinuousStar M] {H : Subgroup Mˣ}
    (k : (unitarySubgroup Mˣ).subgroupOf H) :
    H.unitarySubgroupSubgroupOfContinuousMulEquiv k = H.unitarySubgroupSubgroupOfEquiv k := by
  rfl

/-- The inverse of `unitarySubgroupSubgroupOfContinuousMulEquiv` agrees with the inverse of
`unitarySubgroupSubgroupOfEquiv`. -/
@[simp]
theorem unitarySubgroupSubgroupOfContinuousMulEquiv_symm_apply {M : Type*} [Monoid M] [StarMul M]
    [TopologicalSpace M] [ContinuousStar M] {H : Subgroup Mˣ} (u : H.unitaryPart) :
    H.unitarySubgroupSubgroupOfContinuousMulEquiv.symm u =
      H.unitarySubgroupSubgroupOfEquiv.symm u := by
  rfl

end Subgroup
