/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Field.IsField
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.Localization.FractionRing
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
A zero-reflecting semiring homomorphism into a semifield extends via
`TauCeti.TotalQuotient.liftToSemifield`.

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

/-- A total quotient semiring of the base is also a total quotient of any localization
at regular elements, with the compatible algebra maps. -/
theorem isLocalization_regulars_of_le {S T : Type*} [CommSemiring S] [CommSemiring T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (M : Submonoid R) [IsLocalization M S] [IsLocalization (regulars R) T]
    (hM : M ≤ regulars R) : IsLocalization (regulars S) T := by
  let _ := IsLocalization.isLocalization_of_submonoid_le S T M (regulars R) hM
  refine IsLocalization.of_le ((regulars R).map (algebraMap R S)) (regulars S) ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact mem_regulars.mpr
      ((IsLocalization.isRegular_algebraMap_iff M fun _ hm ↦ mem_regulars.mp (hM hm)).mpr
        (mem_regulars.mp ha))
  · intro x hx
    obtain ⟨⟨a, m⟩, hm⟩ := IsLocalization.surj M x
    have ha : IsRegular a :=
      (IsLocalization.isRegular_algebraMap_iff M fun _ hm ↦ mem_regulars.mp (hM hm)).mp
        (hm ▸ (mem_regulars.mp hx).mul (IsLocalization.map_units S m).isRegular)
    rw [← isUnit_algebraMap_iff (S := T), IsScalarTower.algebraMap_apply R S T, ← hm,
      map_mul, IsUnit.mul_iff] at ha
    exact ha.1

/-- The total quotient inherits zero-sum-freeness. -/
instance [Subsingleton (AddUnits R)] : Subsingleton (AddUnits (TotalQuotient R)) :=
  IsLocalization.subsingleton_addUnits (regulars R) _

variable {S : Type*} [Semifield S]

private theorem isUnit_apply_of_reflectsZero (f : R →+* S) (hf : ∀ a, f a = 0 → a = 0)
    (s : regulars R) : IsUnit (f s) :=
  haveI := f.domain_nontrivial
  isUnit_iff_ne_zero.mpr fun h ↦ (mem_regulars.mp s.property).ne_zero (hf _ h)

/-- A zero-reflecting semiring homomorphism to a semifield extends to the total quotient. -/
def liftToSemifield (f : R →+* S) (hf : ∀ a, f a = 0 → a = 0) : TotalQuotient R →+* S :=
  IsLocalization.lift (isUnit_apply_of_reflectsZero f hf)

@[simp]
theorem liftToSemifield_algebraMap (f : R →+* S) (hf : ∀ a, f a = 0 → a = 0) (a : R) :
    liftToSemifield f hf (algebraMap R (TotalQuotient R) a) = f a :=
  IsLocalization.lift_eq _ a

/-- The lift of an injective homomorphism to a semifield is injective. -/
theorem liftToSemifield_injective (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (liftToSemifield f (fun _ ↦ (map_eq_zero_iff f hf).mp)) :=
  IsLocalization.lift_injective_of_injective _ hf

/-- The lift sends a fraction to the quotient of the images of its numerator and denominator. -/
theorem liftToSemifield_mk' (f : R →+* S) (hf : ∀ a, f a = 0 → a = 0) (a : R) (s : regulars R) :
    liftToSemifield f hf (IsLocalization.mk' (TotalQuotient R) a s) = f a / f s := by
  rw [liftToSemifield, IsLocalization.lift_mk'_spec, mul_comm, div_mul_cancel₀]
  exact (isUnit_apply_of_reflectsZero f hf s).ne_zero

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

section CommRing

variable {R : Type*} [CommRing R]

/-- For a commutative ring, the total quotient is a fraction ring. -/
instance isFractionRing : IsFractionRing R (TotalQuotient R) := by
  rw [IsFractionRing, ← regulars_eq_nonZeroDivisors]
  infer_instance

/-- For a commutative ring, the total quotient is canonically isomorphic to `FractionRing`. -/
def equivFractionRing (R : Type*) [CommRing R] : TotalQuotient R ≃ₐ[R] FractionRing R :=
  IsLocalization.algEquiv R⁰ (TotalQuotient R) (FractionRing R)

theorem equivFractionRing_algebraMap (r : R) :
    equivFractionRing R (algebraMap R (TotalQuotient R) r) = algebraMap R (FractionRing R) r :=
  (equivFractionRing R).commutes r

theorem equivFractionRing_symm_algebraMap (r : R) :
    (equivFractionRing R).symm (algebraMap R (FractionRing R) r) =
      algebraMap R (TotalQuotient R) r :=
  (equivFractionRing R).symm.commutes r

end CommRing

end TotalQuotient

end TauCeti
