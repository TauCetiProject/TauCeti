/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# A fraction ring of a localization is a fraction ring of the base

Let `S` be the localization of a ring `R` at a submonoid `M` of non-zero-divisors. A total ring
of fractions `T` of `S` is then a total ring of fractions of `R`
(`TauCeti.IsFractionRing.of_isLocalization_of_isFractionRing`). Mathlib proves the converse
direction, from a fraction ring of `R` to one of `S`, as
`IsFractionRing.isFractionRing_of_isLocalization`, but only for commutative rings;
`TauCeti.IsFractionRing.isFractionRing_of_isLocalization` proves it for commutative semirings,
where the non-zero-divisor hypothesis is not needed.
This lets a statement about the fraction field of a localization of a domain be reduced to the
fraction field of the domain itself. The non-zero-divisor hypothesis holds whenever a domain is
localized to a nontrivial ring (`TauCeti.IsLocalization.le_nonZeroDivisors_of_nontrivial`, in
`TauCeti.RingTheory.Localization.Defs`).
-/

public section

namespace TauCeti.IsFractionRing

section CommRing

variable {R : Type*} [CommRing R] (M : Submonoid R) (S T : Type*) [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- If `S` is the localization of `R` at a submonoid `M` of non-zero-divisors, then a total ring of
fractions of `S` is a total ring of fractions of `R`. -/
theorem of_isLocalization_of_isFractionRing [IsLocalization M S] [IsFractionRing S T]
    (hM : M ≤ nonZeroDivisors R) : IsFractionRing R T := by
  -- `T` is the localization of `R` at the preimage of the non-zero-divisors of `S`, which are
  -- exactly the non-zero-divisors of `R`, since `R ⟶ S` is injective and localization maps
  -- non-zero-divisors to non-zero-divisors
  have := IsLocalization.localization_localization_isLocalization_of_has_all_units M
    (nonZeroDivisors S) T fun _ hx ↦ hx.mem_nonZeroDivisors
  rwa [le_antisymm (comap_nonZeroDivisors_le_of_injective (IsLocalization.injective S hM))
    (IsLocalization.nonZeroDivisors_le_comap M S)] at this

end CommRing

section CommSemiring

variable {R : Type*} [CommSemiring R] (M : Submonoid R) (S T : Type*) [CommSemiring S]
  [CommSemiring T] [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- If `S` is the localization of a commutative semiring `R` at a submonoid `M`, then a total ring
of fractions `T` of `R` receiving a compatible map from `S` is a total ring of fractions of `S`.
This is Mathlib's `IsFractionRing.isFractionRing_of_isLocalization` for commutative semirings,
without its hypothesis `M ≤ nonZeroDivisors R`, which follows from the others. -/
theorem isFractionRing_of_isLocalization [IsLocalization M S] [IsFractionRing R T] :
    IsFractionRing S T := by
  -- `M` consists of non-zero-divisors, since its elements become units in `T`.
  have hM : M ≤ nonZeroDivisors R := fun m hm ↦ mem_nonZeroDivisors_iff_right.mpr fun x hx ↦ by
    apply (IsLocalization.to_map_eq_zero_iff T le_rfl).mp
    apply ((IsLocalization.map_units S ⟨m, hm⟩).map (algebraMap S T)).mul_left_inj.mp
    simp [← IsScalarTower.algebraMap_apply, ← map_mul, hx]
  -- `T` localizes `S` at the image of `nonZeroDivisors R`; every non-zero-divisor `x` of `S`
  -- divides an element of that image, the numerator `y` of `x = y / s`.
  have := IsLocalization.isLocalization_of_submonoid_le S T M _ hM
  refine IsLocalization.isLocalization_of_is_exists_mul_mem T _ _
    (IsLocalization.map_nonZeroDivisors_le M S) fun ⟨x, hx⟩ ↦ ?_
  obtain ⟨⟨y, s⟩, e⟩ := IsLocalization.surj M x
  refine ⟨algebraMap R S s, y, ?_, by simp [mul_comm, e]⟩
  -- `y` is a non-zero-divisor: `z * y = 0` gives `z * x = 0` in `S`, so `z` maps to zero there.
  rw [SetLike.mem_coe, mem_nonZeroDivisors_iff_right]
  intro z hz
  apply (IsLocalization.to_map_eq_zero_iff S hM).mp
  apply mem_nonZeroDivisors_iff_right.mp hx
  apply (IsLocalization.map_units S s).mul_left_inj.mp
  simp [mul_assoc, e, ← map_mul, hz]

end CommSemiring

end TauCeti.IsFractionRing
