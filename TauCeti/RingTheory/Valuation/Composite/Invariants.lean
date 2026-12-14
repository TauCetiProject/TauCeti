/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.RingTheory.Valuation.Composite.ResidueField
public import TauCeti.RingTheory.Valuation.Composite.ValueGroup
import TauCeti.RingTheory.Valuation.ValuationRing.Quotient

/-!
# Invariants of the valuation induced on a residue field

Let `V ≤ A` be valuation subrings of a field, and let `U` be the image of `V` in the
residue field of `A`. The residue fields of `V` and `U` have the same order. For an
element `a` which is a unit of `A`, the values in the interval from the value of `a`
up to (but excluding) one correspond bijectively for the two valuations. If `a` belongs
to `V`, reduction also preserves the size of the quotient by `a`.
At a residue prime these comparisons give the ramification index, residue degree
and p-rank of the core field.

## References

* A. Prestel and P. Roquette, *Formally p-adic Fields*, Lecture Notes in Mathematics 1050,
  Springer, 1984, pp. 25–27.
-/

public section

open IsLocalRing Set

namespace ValuationSubring

variable {K : Type*} [Field K] {A V : ValuationSubring K}

/-- The embedding of value groups for a composite identifies the intervals below one
starting at the values of a unit of the coarser ring and its residue. -/
theorem bijOn_valueGroupToComapResidue_Ico (U : ValuationSubring (ResidueField A))
    {a : A} (ha : IsUnit a) :
    BijOn (valueGroupToComapResidue U) (Ico (U.valuation (residue A a)) 1)
      (Ico ((A.comapResidue U).valuation a) 1) := by
  have hmono := strictMono_valueGroupToComapResidue U
  have hval : valueGroupToComapResidue U (U.valuation (residue A a)) =
      (A.comapResidue U).valuation a := by
    rw [valueGroupToComapResidue_valuation,
      comapResidueValuation_residue U ((residue_ne_zero_iff_isUnit a).mpr ha)]
  refine ⟨?_, hmono.injective.injOn, ?_⟩
  · rw [mapsTo_iff_image_subset]
    simpa only [hval, map_one] using hmono.image_Ico_subset (a := U.valuation (residue A a))
      (b := 1)
  · intro γ hγ
    -- The coarse value is trapped between the coarse values of a and 1.
    have hker : (A.comapResidue U).mapOfLE A comapResidue_le γ = 1 := by
      have hm := (A.comapResidue U).monotone_mapOfLE A comapResidue_le
      apply le_antisymm
      · simpa only [map_one] using hm hγ.2.le
      · simpa only [mapOfLE_valuation_apply, (A.valuation_eq_one_iff a).mp ha] using hm hγ.1
    let u := Units.mk0 γ (ne_zero_of_map (hker.trans_ne one_ne_zero))
    obtain ⟨δ, he⟩ := (mem_convexKerMapOfLE_comapResidue_iff U (γ := u)).mp
      (mem_convexKerMapOfLE.mpr hker)
    refine ⟨δ, ⟨hmono.le_iff_le.mp ?_, hmono.lt_iff_lt.mp ?_⟩, he⟩
    · rw [he, hval]
      exact hγ.1
    · rw [he, map_one]
      exact hγ.2

/-- An element of the composite has nonzero residue in `U` exactly when it is a unit in
the coarser ring `A`. -/
theorem residueComapResidue_ne_zero_iff_isUnit (U : ValuationSubring (ResidueField A))
    (a : A.comapResidue U) :
    residueComapResidue U a ≠ 0 ↔ IsUnit (inclusion _ A comapResidue_le a) := by
  rw [← Subtype.val_injective.ne_iff, coe_residueComapResidue_apply]
  exact residue_ne_zero_iff_isUnit _

/-- Reduction preserves the quotient cardinality for a principal ideal of the composite
whose generator is a unit in the coarser ring. -/
theorem natCard_quotient_span_residueComapResidue (U : ValuationSubring (ResidueField A))
    {a : A.comapResidue U} (ha : IsUnit (inclusion _ A comapResidue_le a)) :
    Nat.card (U ⧸ Ideal.span {residueComapResidue U a}) =
      Nat.card (A.comapResidue U ⧸ Ideal.span {a}) := by
  have hne := (residueComapResidue_ne_zero_iff_isUnit U a).mpr ha
  have hmap : (Ideal.span {a}).map (residueComapResidue U) =
      Ideal.span {residueComapResidue U a} := by rw [Ideal.map_span, image_singleton]
  have hb := Ideal.quotientMap_bijective_of_map_ne_bot _ (residueComapResidue_surjective U)
    (hmap.trans_ne (Ideal.span_singleton_eq_bot.not.mpr hne))
  rw [Nat.card_congr (Equiv.ofBijective _ hb), hmap]

variable (A) (h : V ≤ A)

/-- The induced valuation on the residue field of a coarsening has the same residue
field cardinality as the original valuation. -/
@[simp]
theorem natCard_residueField_mapResidue :
    Nat.card (ResidueField (A.mapResidue h)) = Nat.card (ResidueField V) := by
  obtain ⟨U, rfl⟩ := exists_comapResidue_eq h
  rw [mapResidue_comapResidue, Nat.card_congr (residueFieldComapResidueEquiv U).toEquiv]

/-- Coarsening by a valuation for which `a` is a unit preserves the number of values
between the value of `a` (inclusive) and one (exclusive) in the induced valuation. -/
theorem encard_Ico_mapResidue {a : A} (ha : IsUnit a) :
    (Ico ((A.mapResidue h).valuation (residue A a)) 1).encard =
      (Ico (V.valuation a) 1).encard := by
  obtain ⟨U, rfl⟩ := exists_comapResidue_eq h
  rw [mapResidue_comapResidue]
  have hb := bijOn_valueGroupToComapResidue_Ico U ha
  rw [← hb.image_eq, hb.injOn.encard_image]

/-- Reduction to the residue field of a coarsening preserves the order of the quotient
by a natural number that is a unit in the coarser ring. -/
theorem natCard_quotient_span_natCast_mapResidue {n : ℕ} (hn : IsUnit (n : A)) :
    Nat.card (A.mapResidue h ⧸ Ideal.span {(n : A.mapResidue h)}) =
      Nat.card (V ⧸ Ideal.span {(n : V)}) := by
  obtain ⟨U, rfl⟩ := exists_comapResidue_eq h
  rw [mapResidue_comapResidue, ← map_natCast (residueComapResidue U)]
  apply natCard_quotient_span_residueComapResidue
  simpa only [map_natCast] using hn

end ValuationSubring
