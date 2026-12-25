/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.RingTheory.Valuation.Extension

/-!
# Unit groups of valuation subrings

A nonzero power of a field unit lies in the unit group of a valuation subring exactly when
that unit does. Consequently a root in the field of a unit of the valuation subring is itself
a unit of the valuation subring. This permits local power equations to be read in the unit
group.

For field elements, membership in the unit group `Aˣ` and in the principal unit group `1 + 𝔪` of a
valuation subring `A` is written with `Subgroup.ofUnits`: it means valuation `1`, respectively
`v (x - 1) < 1` (`ValuationSubring.mem_ofUnits_unitGroup_iff`,
`ValuationSubring.mem_ofUnits_principalUnitGroup_iff`). A subgroup `S` of `Kˣ` that contains the
principal units therefore contains `1 + z` and `1 - z` whenever `v z < 1`.

The file also records that `-1` lies in the unit group of every valuation subring, with residue
`-1` (`ValuationSubring.unitGroupToResidueFieldUnits_neg_one`); signs `(-1) ^ n` such as the one in
the tame symbol `Valuation.tameSymbol` are reduced to the residue field this way.

Finally, for an extension `vL` of a valuation `vK` along a field extension `L / K`
(`Valuation.HasExtension`), a unit of `K` lies in the unit group of the valuation ring of `vK`
exactly when its image lies in that of `vL`, and reduction to the residue fields commutes with the
induced residue-field embedding (`Valuation.HasExtension.unitGroupToResidueFieldUnits_map`). This
is how residues of units, such as tame symbols, are compared along a field extension.

The principal units at `A`, Mathlib's `ValuationSubring.principalUnitGroup`, are also given as a
subgroup of `Kˣ` written additively (`ValuationSubring.principalUnits`). A Galois group acts on
`Additive Kˣ` by `Additive.distribMulAction`, and its element `δ` maps the principal units at `A`
onto those at `δ • A`.
-/

public section

namespace ValuationSubring

variable {K : Type*} [Field K]

/-- A field unit belongs to the unit group of a valuation subring if and only if
one of its nonzero powers does. -/
theorem pow_mem_unitGroup_iff (A : ValuationSubring K) {n : ℕ} (hn : n ≠ 0) {x : Kˣ} :
    x ^ n ∈ A.unitGroup ↔ x ∈ A.unitGroup := by
  simp only [mem_unitGroup_iff, Units.val_pow_eq_pow_val, map_pow, pow_eq_one_iff_left hn]

/-- `-1` is a unit of every valuation subring. -/
theorem neg_one_mem_unitGroup (A : ValuationSubring K) : (-1 : Kˣ) ∈ A.unitGroup := by
  simp [mem_unitGroup_iff]

/-- A field element is a unit of a valuation subring if and only if it has valuation `1`. This is
`ValuationSubring.mem_unitGroup_iff` for elements of `K`. -/
@[simp]
theorem mem_ofUnits_unitGroup_iff (A : ValuationSubring K) {x : K} :
    x ∈ A.unitGroup.ofUnits ↔ A.valuation x = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨u, hu, rfl⟩ := A.unitGroup.exists_mem_ofUnits_val_eq h
    exact (A.mem_unitGroup_iff u).1 hu
  · have hx : x ≠ 0 := by rintro rfl; simp at h
    exact A.unitGroup.mem_ofUnits ((A.mem_unitGroup_iff (Units.mk0 x hx)).2 h) (Units.val_mk0 hx)

/-- A field element `x` is a principal unit of a valuation subring if and only if `x - 1` has
valuation less than `1`. This is `ValuationSubring.mem_principalUnitGroup_iff` for elements of
`K`. -/
@[simp]
theorem mem_ofUnits_principalUnitGroup_iff (A : ValuationSubring K) {x : K} :
    x ∈ A.principalUnitGroup.ofUnits ↔ A.valuation (x - 1) < 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨u, hu, rfl⟩ := A.principalUnitGroup.exists_mem_ofUnits_val_eq h
    exact (A.mem_principalUnitGroup_iff u).1 hu
  · have hx : x ≠ 0 := by rintro rfl; simp at h
    exact A.principalUnitGroup.mem_ofUnits
      ((A.mem_principalUnitGroup_iff (Units.mk0 x hx)).2 h) (Units.val_mk0 hx)

/-- If the principal units of `A` lie in `S`, then `1 + z ∈ S` whenever `v z < 1`. -/
theorem one_add_mem_ofUnits (A : ValuationSubring K) {S : Subgroup Kˣ}
    (hS : A.principalUnitGroup ≤ S) {z : K} (hz : A.valuation z < 1) : 1 + z ∈ S.ofUnits :=
  Subgroup.ofUnits_mono hS (by simpa using hz)

/-- If the principal units of `A` lie in `S`, then `1 - z ∈ S` whenever `v z < 1`. -/
theorem one_sub_mem_ofUnits (A : ValuationSubring K) {S : Subgroup Kˣ}
    (hS : A.principalUnitGroup ≤ S) {z : K} (hz : A.valuation z < 1) : 1 - z ∈ S.ofUnits :=
  Subgroup.ofUnits_mono hS (by simpa using hz)

/-- If the units of `A` lie in `H`, then an element outside `H` does not have valuation `1`. -/
theorem valuation_ne_one_of_notMem (A : ValuationSubring K) {H : Subgroup Kˣ}
    (hH : A.unitGroup ≤ H) {x : K} (hx : x ∉ H.ofUnits) : A.valuation x ≠ 1 :=
  fun h ↦ hx (Subgroup.ofUnits_mono hH (A.mem_ofUnits_unitGroup_iff.2 h))

/-- The residue of the unit `-1` of a valuation subring is `-1`. -/
@[simp]
theorem unitGroupToResidueFieldUnits_neg_one (A : ValuationSubring K) :
    A.unitGroupToResidueFieldUnits ⟨-1, A.neg_one_mem_unitGroup⟩ = -1 := by
  have h : ((A.unitGroupMulEquiv ⟨-1, A.neg_one_mem_unitGroup⟩ : Aˣ) : A) = -1 :=
    Subtype.ext (by simp)
  ext
  rw [coe_unitGroupToResidueFieldUnits_apply, h, Units.val_neg, Units.val_one, map_neg, map_one]
  -- The two sides differ only in the `Neg` and `One` instances of `A ⧸ maximalIdeal A` and of
  -- `IsLocalRing.ResidueField A`, which is defined as that quotient.
  rfl

/-- The principal units at a valuation subring `A` of `K`, inside the additive group of units: the
additive form of Mathlib's `ValuationSubring.principalUnitGroup`. -/
noncomputable def principalUnits (A : ValuationSubring K) : AddSubgroup (Additive Kˣ) :=
  Subgroup.toAddSubgroup A.principalUnitGroup

/-- `x` is a principal unit at `A` exactly when `x - 1` has valuation less than `1` at `A`. -/
@[simp]
theorem mem_principalUnits {A : ValuationSubring K} {x : Additive Kˣ} :
    x ∈ A.principalUnits ↔ A.valuation ((x.toMul : K) - 1) < 1 :=
  A.mem_principalUnitGroup_iff _

end ValuationSubring

namespace Valuation.HasExtension

variable {K L Γ₀ Γ₁ : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]
  (vK : Valuation K Γ₀) (vL : Valuation L Γ₁) [vK.HasExtension vL]

/-- For an extension `vL` of `vK`, the image of a unit of `K` is a unit of the valuation ring of
`vL` if and only if the unit is one of the valuation ring of `vK`. -/
theorem map_mem_unitGroup_iff {x : Kˣ} :
    Units.map (algebraMap K L : K →* L) x ∈ vL.valuationSubring.unitGroup ↔
      x ∈ vK.valuationSubring.unitGroup := by
  rw [Valuation.mem_unitGroup_iff, Valuation.mem_unitGroup_iff, Units.coe_map,
    MonoidHom.coe_ofClass, val_map_eq_one_iff vK vL]

/-- **Residues of units commute with a valuation extension.** For an extension `vL` of `vK` and a
unit `x` of the valuation ring of `vK`, the residue of the image of `x` is the image of the residue
of `x` under the residue-field embedding. -/
theorem unitGroupToResidueFieldUnits_map {x : Kˣ} (hx : x ∈ vK.valuationSubring.unitGroup) :
    vL.valuationSubring.unitGroupToResidueFieldUnits
        ⟨Units.map (algebraMap K L : K →* L) x, (map_mem_unitGroup_iff vK vL).2 hx⟩ =
      Units.map (algebraMap (IsLocalRing.ResidueField vK.valuationSubring)
        (IsLocalRing.ResidueField vL.valuationSubring) : _ →* _)
        (vK.valuationSubring.unitGroupToResidueFieldUnits ⟨x, hx⟩) := by
  ext
  simp only [ValuationSubring.coe_unitGroupToResidueFieldUnits_apply, Units.coe_map,
    MonoidHom.coe_ofClass, ← IsLocalRing.residue_def, algebraMap_residue_eq_residue_algebraMap]
  refine congrArg _ (Subtype.ext ?_)
  simp

end Valuation.HasExtension
