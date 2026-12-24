/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Norm.Units
public import TauCeti.RingTheory.Valuation.Discrete.UnitPart
public import TauCeti.RingTheory.Valuation.Ramification.Idx
import TauCeti.RingTheory.DiscreteValuationRing.Norm
import TauCeti.RingTheory.Norm.FractionRing
import TauCeti.RingTheory.Valuation.Discrete.Basic
import TauCeti.RingTheory.Valuation.Discrete.HasExtension
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.RingTheory.Valuation.UnitGroup
import TauCeti.RingTheory.Valuation.ValuationRing.Free

/-!
# Orders and unit parts of norms

Let `E / F` be a field extension and let `w` be a valuation on `E` extending a valuation `v` on
`F`, such that the valuation ring of `w` is a finite module over that of `v`. This holds for a
finite extension of a complete discretely valued field, where `w` is
`Valuation.normalizedExtension` (`Valuation.moduleFinite_valuationSubring_normalizedExtension`), and
it forces `w` to be the only extension of `v`. Let `e` be the ramification index and `f` the
residue degree, and let `N` be the norm of `E / F` and `N_{l/k}` that of the residue fields. For
rank-one discrete `v` this file proves

* `res(N u) = N_{l/k}(res u) ^ e` for a unit `u` of the valuation ring of `w`;

and for surjective `ℤᵐ⁰`-valued `v` and `w`

* `ord_v(N y) = f · ord_w y` for `y ∈ E`;
* a formula for the reduced unit part of `N y` for every `y ∈ Eˣ`, which contains the leading
  coefficient of the norm of a uniformizer, with its sign.

Neither `E / F` nor `l / k` needs to be separable. These are the field-level forms of the results of
`TauCeti.RingTheory.DiscreteValuationRing.Norm`.

## Main results

* `Valuation.HasExtension.norm_coe_valuationSubring`: the norm of `E / F` restricts to the norm of
  the valuation rings.
* `Valuation.HasExtension.normUnits_mem_unitGroup`: the norm of a unit of the valuation ring is one.
* `Valuation.HasExtension.unitGroupToResidueFieldUnits_normUnits`: `res(N u) = N_{l/k}(res u) ^ e`.
* `Valuation.HasExtension.ord_norm`: `ord_v(N y) = f · ord_w y`.
* `Valuation.HasExtension.unitPartResidue_normUnits`: the reduced unit part of a norm.

## References

* J.-P. Serre, *Local Fields*, GTM 67, Springer, 1979, Chapter II, §2.
* P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Lemma 7.3.10 and
  Proposition A.6.8.
-/

public section

open IsLocalRing TauCeti

open scoped WithZero

namespace Valuation.HasExtension

section General

variable {F E Γ₀ Γ₁ : Type*} [Field F] [Field E] [Algebra F E]
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁] (v : Valuation F Γ₀)
  (w : Valuation E Γ₁) [v.HasExtension w] [Module.Finite v.valuationSubring w.valuationSubring]

/-- The valuation ring of `w` is free over that of `v`, being finite and torsion-free. -/
private theorem free_valuationSubring :
    Module.Free v.valuationSubring w.valuationSubring :=
  have : Module.IsTorsionFree v.valuationSubring w.valuationSubring :=
    HasExtension.instIsTorsionFreeInteger
  inferInstance

/-- The norm of `E / F` on the valuation ring of `w` is the norm of that ring over the valuation
ring of `v`. -/
theorem norm_coe_valuationSubring (x : w.valuationSubring) :
    Algebra.norm F (x : E) = (Algebra.norm v.valuationSubring x : F) := by
  have := HasExtension.free_valuationSubring v w
  rw [← Algebra.fractionNorm_eq_norm v.valuationSubring w.valuationSubring F E]
  exact Algebra.fractionNorm_algebraMap v.valuationSubring w.valuationSubring F E x

/-- The norm of a unit of the valuation ring of `w` is a unit of the valuation ring of `v`. -/
theorem normUnits_mem_unitGroup {u : Eˣ} (hu : u ∈ w.valuationSubring.unitGroup) :
    Algebra.normUnits F u ∈ v.valuationSubring.unitGroup := by
  let u' := w.valuationSubring.unitGroupMulEquiv ⟨u, hu⟩
  have : Algebra.normUnits F u =
      v.valuationSubring.unitGroupMulEquiv.symm (Algebra.normUnits v.valuationSubring u') := by
    ext
    simp [u', ← norm_coe_valuationSubring v w]
  exact this ▸ SetLike.coe_mem _

/-- If the valuation ring of `w` is a finite module over that of `v`, and `v` is rank-one discrete,
then so is `w`. -/
private theorem isRankOneDiscrete [v.IsRankOneDiscrete] : w.IsRankOneDiscrete :=
  have : Module.IsTorsionFree v.valuationSubring w.valuationSubring :=
    HasExtension.instIsTorsionFreeInteger
  have : FiniteDimensional F E := Module.Finite.of_isLocalization v.valuationSubring
    w.valuationSubring (nonZeroDivisors v.valuationSubring)
  .of_finite v w

/-- **The residue of the norm of a unit** `u` of the valuation ring of `w` is
`N_{l/k}(res u) ^ e`, where `l / k` is the extension of residue fields and `e` is the ramification
index, for a rank-one discrete valuation `v`. -/
theorem unitGroupToResidueFieldUnits_normUnits [v.IsRankOneDiscrete] {u : Eˣ}
    (hu : u ∈ w.valuationSubring.unitGroup) :
    v.valuationSubring.unitGroupToResidueFieldUnits
        ⟨Algebra.normUnits F u, normUnits_mem_unitGroup v w hu⟩ =
      Algebra.normUnits (ResidueField v.valuationSubring)
        (w.valuationSubring.unitGroupToResidueFieldUnits ⟨u, hu⟩) ^ w.ramificationIdx F := by
  have := isRankOneDiscrete v w
  have := free_valuationSubring v w
  ext
  rw [ramificationIdx_eq_ideal_ramificationIdx v w, Units.val_pow_eq_pow_val,
    Algebra.coe_normUnits, ValuationSubring.coe_unitGroupToResidueFieldUnits_apply,
    ValuationSubring.coe_unitGroupToResidueFieldUnits_apply, ← residue_def, ← residue_def,
    ← IsDiscreteValuationRing.residue_norm]
  refine congrArg _ (Subtype.ext ?_)
  simp [← norm_coe_valuationSubring v w]

end General

variable {F E : Type*} [Field F] [Field E] [Algebra F E] (v : Valuation F ℤᵐ⁰)
  (w : Valuation E ℤᵐ⁰) [v.HasExtension w] [Module.Finite v.valuationSubring w.valuationSubring]

/-- The integral form of the two lemmas below: for `t ∈ F` and `s ∈ E` of order one, `N s = t ^ f c`
with `c` in the valuation ring of `v`, and the residue of `c` is the unit
`(-1) ^ ((e - 1) f) N_{l/k}(d)⁻¹`, where `d` is the reduced unit part of `t` relative to `s`. -/
private theorem exists_norm_eq_pow_mul (t : Fˣ) (ht : v.ord (t : F) = 1) (s : Eˣ)
    (hs : w.ord (s : E) = 1) :
    ∃ c : v.valuationSubring, Algebra.norm F (s : E) =
        t ^ Module.finrank (ResidueField v.valuationSubring) (ResidueField w.valuationSubring) * c ∧
      residue _ c = ((-1) ^ ((w.ramificationIdx F - 1) *
          Module.finrank (ResidueField v.valuationSubring) (ResidueField w.valuationSubring)) *
        (Algebra.normUnits (ResidueField v.valuationSubring)
          (w.unitPartResidue s hs (Units.map (algebraMap F E : F →* E) t)))⁻¹ :
        (ResidueField v.valuationSubring)ˣ) := by
  have hv := v.surjective_iff_exists_ord_eq_one.2 ⟨t, ht⟩
  have hw := w.surjective_iff_exists_ord_eq_one.2 ⟨s, hs⟩
  have := IsRankOneDiscrete.of_surjective hv
  have := IsRankOneDiscrete.of_surjective hw
  have := free_valuationSubring v w
  set t' := Units.map (algebraMap F E : F →* E) t
  let π : v.valuationSubring := ⟨t, v.mem_valuationSubring_iff_ord_nonneg.2 (by simp [ht])⟩
  let ϖ : w.valuationSubring := ⟨s, w.mem_valuationSubring_iff_ord_nonneg.2 (by simp [hs])⟩
  have hϖ : Irreducible ϖ := (w.irreducible_iff_ord_eq_one hw ϖ).2 hs
  have ht' : w.ord (t' : E) = w.ramificationIdx F := by
    simp [t', ord_algebraMap_of_surjective v w hv hw, ht]
  let u := w.unitPartUnits s hs t'
  have hures : residue _ ((u⁻¹ : w.valuationSubringˣ) : w.valuationSubring) =
      ((w.unitPartResidue s hs t')⁻¹ : (ResidueField w.valuationSubring)ˣ) := by
    rw [map_units_inv, Units.val_inv_eq_inv_val,
      w.coe_unitPartResidue_eq_residue s hs (x := (u : w.valuationSubring))
        (by simp [u, Units.val_zpow_eq_zpow_val])]
  -- `s ^ e = t u⁻¹` in the valuation ring of `w`.
  have hu : ϖ ^ (maximalIdeal w.valuationSubring).ramificationIdx v.valuationSubring =
      algebraMap v.valuationSubring w.valuationSubring π * (u⁻¹ : w.valuationSubringˣ) := by
    rw [← ramificationIdx_eq_ideal_ramificationIdx v w, Units.eq_mul_inv_iff_mul_eq]
    ext
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, coe_unitPartUnits, ht', ϖ, π, u,
      zpow_neg, zpow_natCast]
    rw [mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ s.ne_zero), mul_one]
    simp [t']
  obtain ⟨c, hc, hcres⟩ := IsDiscreteValuationRing.exists_norm_eq_pow_mul_of_irreducible hϖ hu
  refine ⟨c, ?_, ?_⟩
  · rw [show (s : E) = ϖ from rfl, norm_coe_valuationSubring v w, hc,
      IsLocalRing.inertiaDeg_maximalIdeal]
    simp [π]
  · rw [hcres, ← ramificationIdx_eq_ideal_ramificationIdx v w, IsLocalRing.inertiaDeg_maximalIdeal,
      hures, ← Algebra.coe_normUnits, _root_.map_inv]
    simp

/-- The norm of an element of order one has order `f`; the case `w.ord y = 1` of `ord_norm`. -/
private theorem ord_norm_of_ord_eq_one (t : Fˣ) (ht : v.ord (t : F) = 1) (s : Eˣ)
    (hs : w.ord (s : E) = 1) :
    v.ord (Algebra.norm F (s : E)) =
      Module.finrank (ResidueField v.valuationSubring) (ResidueField w.valuationSubring) := by
  obtain ⟨c, hc, hcres⟩ := exists_norm_eq_pow_mul v w t ht s hs
  -- `c` is a unit, because its residue is one.
  have hcu : IsUnit c := (residue_ne_zero_iff_isUnit c).1 (hcres ▸ Units.ne_zero _)
  have hc0 : (c : F) ≠ 0 := by simpa using hcu.ne_zero
  rw [hc, v.ord_mul (by simp) (by simpa using hc0), ord_pow, ht,
    (v.isUnit_iff_ord_eq_zero hc0).1 hcu]
  simp

/-- The leading coefficient of the norm of an element `s` of order one; the case `y = s` of
`unitPartResidue_normUnits`. -/
private theorem unitPartResidue_normUnits_self (t : Fˣ) (ht : v.ord (t : F) = 1) (s : Eˣ)
    (hs : w.ord (s : E) = 1) :
    v.unitPartResidue t ht (Algebra.normUnits F s) =
      (-1) ^ ((w.ramificationIdx F - 1) *
        Module.finrank (ResidueField v.valuationSubring) (ResidueField w.valuationSubring)) *
      (Algebra.normUnits (ResidueField v.valuationSubring)
        (w.unitPartResidue s hs (Units.map (algebraMap F E : F →* E) t)))⁻¹ := by
  obtain ⟨c, hc, hcres⟩ := exists_norm_eq_pow_mul v w t ht s hs
  ext
  rw [v.coe_unitPartResidue_eq_residue t ht (x := c), hcres]
  rw [coe_unitPart, Units.val_mul, Units.val_zpow_eq_zpow_val, Algebra.coe_normUnits,
    ord_norm_of_ord_eq_one v w t ht s hs, hc, zpow_neg, zpow_natCast, mul_right_comm,
    mul_inv_cancel₀ (pow_ne_zero _ t.ne_zero), one_mul]

/-- **The order of a norm** is `ord_v(N y) = f · ord_w y`, where `f` is the residue degree. -/
theorem ord_norm (hv : Function.Surjective v) (hw : Function.Surjective w) (y : E) :
    v.ord (Algebra.norm F y) =
      Module.finrank (ResidueField v.valuationSubring) (ResidueField w.valuationSubring) *
        w.ord y := by
  have := free_valuationSubring v w
  rcases eq_or_ne y 0 with rfl | hy
  · have h := norm_coe_valuationSubring v w 0
    rw [Algebra.norm_zero] at h
    simpa using congrArg v.ord h
  lift y to Eˣ using hy.isUnit
  obtain ⟨t, ht⟩ := v.surjective_iff_exists_ord_eq_one.1 hv
  obtain ⟨s, hs⟩ := w.surjective_iff_exists_ord_eq_one.1 hw
  have hu := (v.mem_unitGroup_iff_ord_eq_zero _).1
    (normUnits_mem_unitGroup v w (w.unitPart s hs y).property)
  rw [← Algebra.coe_normUnits, w.eq_zpow_mul_unitPart s hs y, map_mul, map_zpow, Units.val_mul,
    ord_units_mul, hu, Units.val_zpow_eq_zpow_val, ord_zpow, Algebra.coe_normUnits,
    ord_norm_of_ord_eq_one v w t ht s hs, ← w.eq_zpow_mul_unitPart s hs y]
  ring

/-- **The reduced unit part of a norm.** Let `t ∈ Fˣ` and `s ∈ Eˣ` have order one, and let `c` be
the reduced unit part of `t` relative to `s`, that is `t = u s ^ e` with `u` reducing to `c`. If
`y = s ^ m u'` with `u'` a unit of the valuation ring of `w`, then the reduced unit part of `N y`
relative to `t` is `N_{l/k}(res u') ^ e · ((-1) ^ ((e - 1) f) N_{l/k}(c)⁻¹) ^ m`. -/
theorem unitPartResidue_normUnits (t : Fˣ) (ht : v.ord (t : F) = 1) (s : Eˣ)
    (hs : w.ord (s : E) = 1) (y : Eˣ) :
    v.unitPartResidue t ht (Algebra.normUnits F y) =
      Algebra.normUnits (ResidueField v.valuationSubring) (w.unitPartResidue s hs y) ^
          w.ramificationIdx F *
        ((-1) ^ ((w.ramificationIdx F - 1) *
          Module.finrank (ResidueField v.valuationSubring) (ResidueField w.valuationSubring)) *
        (Algebra.normUnits (ResidueField v.valuationSubring)
          (w.unitPartResidue s hs (Units.map (algebraMap F E : F →* E) t)))⁻¹) ^ w.ord (y : E) := by
  have := IsRankOneDiscrete.of_surjective (v.surjective_iff_exists_ord_eq_one.2 ⟨t, ht⟩)
  have hu := normUnits_mem_unitGroup v w (w.unitPart s hs y).property
  conv_lhs => rw [w.eq_zpow_mul_unitPart s hs y]
  rw [map_mul, map_zpow, map_mul, map_zpow,
    unitPartResidue_normUnits_self v w t ht s hs, mul_comm,
    v.unitPartResidue_of_ord_eq_zero t ht ((v.mem_unitGroup_iff_ord_eq_zero _).1 hu),
    unitGroupToResidueFieldUnits_normUnits v w (w.unitPart s hs y).property,
    ← w.unitPartResidue_apply s hs y]

end Valuation.HasExtension
