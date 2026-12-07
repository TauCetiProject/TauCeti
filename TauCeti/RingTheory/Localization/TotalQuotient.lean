/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Field.IsField
public import Mathlib.RingTheory.Localization.Defs
public import TauCeti.Algebra.Regular.Submonoid
public import TauCeti.RingTheory.Localization.Defs

import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# Total quotients of commutative semirings

The total quotient `TauCeti.TotalQuotient R` of a commutative semiring `R` is its localization at
the submonoid `TauCeti.regulars R` of regular elements. The canonical map from `R` is injective,
and Mathlib's `IsLocalization` API supplies the universal property: a semiring map out of `R`
extends to the total quotient, necessarily uniquely, exactly when it sends regular elements to
units (`IsLocalization.lift`, `IsLocalization.ringHom_ext` and `IsLocalization.isUnit_comp`).

For a commutative ring the regular elements are the non-zero-divisors
(`TauCeti.regulars_eq_nonZeroDivisors`), so the total quotient is Mathlib's `FractionRing`. For
semirings the two submonoids can differ, and this localization is the one that keeps `R` inside.

Any localization of a commutative semiring in which sums vanish only when every summand does
inherits this property (`IsLocalization.subsingleton_addUnits`). The total quotient of a
semiring domain is a semifield, in which a fraction is the quotient of its numerator by its
denominator.
-/

public section

noncomputable section

open scoped nonZeroDivisors

namespace TauCeti

/-- The total quotient of a commutative semiring: its localization at all regular elements. -/
abbrev TotalQuotient (R : Type*) [CommSemiring R] := Localization (regulars R)

namespace TotalQuotient

variable {R : Type*} [CommSemiring R]

/-- A commutative semiring embeds in its total quotient. -/
instance : FaithfulSMul R (TotalQuotient R) :=
  (faithfulSMul_iff_algebraMap_injective R _).mpr <|
    IsLocalization.injectiveₛ _ fun _ ↦ mem_regulars.mp

/-- In a total quotient semiring, a base element is a unit exactly when it is regular. -/
theorem isUnit_algebraMap_iff {S : Type*} [CommSemiring S] [Algebra R S]
    [IsLocalization (regulars R) S] {a : R} : IsUnit (algebraMap R S a) ↔ IsRegular a := by
  rw [IsLocalization.algebraMap_isUnit_iff (regulars R)]
  exact ⟨fun ⟨s, hs, b, hb⟩ ↦ (hb ▸ mem_regulars.mp hs).of_mul_left,
    fun ha ↦ ⟨a, mem_regulars.mpr ha, dvd_rfl⟩⟩

/-- Localizing at regular elements preserves and reflects regularity of base elements. -/
theorem isRegular_algebraMap_iff {S : Type*} [CommSemiring S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] (hM : M ≤ regulars R) {a : R} :
    IsRegular (algebraMap R S a) ↔ IsRegular a := by
  constructor
  · intro h
    apply (Commute.isRegular_iff (Commute.all _)).mpr
    intro x y hxy
    apply IsLocalization.injectiveₛ S (fun _ hm ↦ mem_regulars.mp (hM hm))
    apply h.left
    simpa only [map_mul] using congrArg (algebraMap R S) hxy
  · intro h
    rw [← IsLocalization.toLocalizationMap_apply M S]
    exact (IsLocalization.toLocalizationMap M S).map_isRegular h

/-- A total quotient semiring of the base is also a total quotient of any localization
at regular elements, with the compatible algebra maps. -/
theorem isLocalization_of_isLocalization {S T : Type*} [CommSemiring S] [CommSemiring T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (M : Submonoid R) [IsLocalization M S] [IsLocalization (regulars R) T]
    (hM : M ≤ regulars R) : IsLocalization (regulars S) T := by
  let _ := IsLocalization.isLocalization_of_submonoid_le S T M (regulars R) hM
  refine IsLocalization.of_le ((regulars R).map (algebraMap R S)) (regulars S) ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact mem_regulars.mpr ((isRegular_algebraMap_iff M hM).mpr (mem_regulars.mp ha))
  · intro x hx
    obtain ⟨⟨a, m⟩, hm⟩ := IsLocalization.surj M x
    have ha : IsRegular a := (isRegular_algebraMap_iff M hM).mp
      (hm ▸ (mem_regulars.mp hx).mul (IsLocalization.map_units S m).isRegular)
    rw [← isUnit_algebraMap_iff (S := T), IsScalarTower.algebraMap_apply R S T, ← hm,
      map_mul, IsUnit.mul_iff] at ha
    exact ha.1

/-- The total quotient inherits zero-sum-freeness. -/
instance [Subsingleton (AddUnits R)] : Subsingleton (AddUnits (TotalQuotient R)) :=
  IsLocalization.subsingleton_addUnits (regulars R) _

/-- The total quotient of a semiring domain satisfies `IsField`: every nonzero element has a
multiplicative inverse, so it carries a semifield structure (a field only when `R` is a ring). -/
theorem isField [IsDomain R] : IsField (TotalQuotient R) where
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one <|
    FaithfulSMul.algebraMap_injective R (TotalQuotient R) (by simpa using h)⟩
  mul_comm := mul_comm
  mul_inv_cancel {a} ha := by
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (regulars R) a
    have hr : r ∈ regulars R :=
      mem_regulars_iff_ne_zero.mpr (IsLocalization.ne_zero_of_mk'_ne_zero ha)
    exact ⟨IsLocalization.mk' _ (s : R) ⟨r, hr⟩, IsLocalization.mk'_mul_mk'_eq_one' r s hr⟩

/-- The total quotient of a semiring domain is a semifield. -/
instance [IsDomain R] : Semifield (TotalQuotient R) :=
  isField.toSemifield

/-- In the total quotient of a semiring domain, a fraction is the quotient of the images of its
numerator and denominator. -/
theorem mk'_eq_div [IsDomain R] (r : R) (s : regulars R) :
    IsLocalization.mk' (TotalQuotient R) r s =
      algebraMap R (TotalQuotient R) r / algebraMap R (TotalQuotient R) s := by
  rw [eq_div_iff (IsLocalization.map_units _ s).ne_zero, IsLocalization.mk'_spec]

end TotalQuotient

end TauCeti
