/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.RingTheory.Valuation.Extension
import Mathlib.Algebra.CharP.Lemmas
import TauCeti.RingTheory.Valuation.ValuationSubring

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
principal units therefore contains `1 + z` and `1 - z` whenever `v z < 1`. The principal units of a
pulled-back valuation subring `A.comap f` are the units that `f` maps to principal units of `A`
(`ValuationSubring.mem_principalUnitGroup_comap_iff`). The trivial valuation subring `⊤` has only
the principal unit `1` (`ValuationSubring.principalUnitGroup_top`).

If the residue field has exponential characteristic `p`, a `p`-th root of a principal unit is a
principal unit (`ValuationSubring.valuation_sub_one_lt_one_of_valuation_pow_sub_one_lt_one`).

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

/-- If the residue field has exponential characteristic `p` and `y ^ p` is a principal unit, then
so is `y`: its residue is a `p`-th root of `1`. -/
theorem valuation_sub_one_lt_one_of_valuation_pow_sub_one_lt_one (A : ValuationSubring K) {p : ℕ}
    [ExpChar (IsLocalRing.ResidueField A) p] {y : K} (hy : A.valuation (y ^ p - 1) < 1) :
    A.valuation (y - 1) < 1 := by
  have hp := expChar_ne_zero (IsLocalRing.ResidueField A) p
  have h1 : A.valuation y = 1 := by
    have := A.valuation.map_eq_of_sub_lt (x := 1) (y := y ^ p) (by simpa using hy)
    rwa [map_pow, map_one, pow_eq_one_iff_left hp] at this
  set ya : A := ⟨y, (A.valuation_le_one_iff y).1 h1.le⟩
  have hm : ya ^ p - 1 ∈ IsLocalRing.maximalIdeal A :=
    (A.valuation_lt_one_iff _).2 (by simpa [ya] using hy)
  have : ya - 1 ∈ IsLocalRing.maximalIdeal A := by
    rw [← IsLocalRing.residue_eq_zero_iff] at hm ⊢
    rw [map_sub, map_one] at hm ⊢
    rw [← pow_eq_zero_iff hp, sub_pow_expChar, one_pow, ← map_pow]
    exact hm
  simpa [ya] using (A.valuation_lt_one_iff _).1 this

/-- The only principal unit of the trivial valuation subring is `1`. -/
@[simp]
theorem principalUnitGroup_top : (⊤ : ValuationSubring K).principalUnitGroup = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun u hu ↦ ?_
  by_contra hne
  have h0 : (u : K) - 1 ≠ 0 := sub_ne_zero.2 (Units.val_eq_one.not.2 hne)
  have h1 := ((⊤ : ValuationSubring K).valuation_le_one_iff ((u : K) - 1)⁻¹).2 (mem_top _)
  rw [map_inv₀, inv_le_one₀ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 h0))] at h1
  exact h1.not_gt ((mem_principalUnitGroup_iff _ _).1 hu)

/-- A unit is a principal unit of a pulled-back valuation subring exactly when its image is a
principal unit. -/
@[simp]
theorem mem_principalUnitGroup_comap_iff {L : Type*} [Field L] {A : ValuationSubring L}
    {f : K →+* L} {u : Kˣ} :
    u ∈ (A.comap f).principalUnitGroup ↔ Units.map (f : K →* L) u ∈ A.principalUnitGroup := by
  rw [mem_principalUnitGroup_iff, mem_principalUnitGroup_iff, ← mem_nonunits_iff,
    ← mem_nonunits_iff, mem_nonunits_comap]
  simp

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
