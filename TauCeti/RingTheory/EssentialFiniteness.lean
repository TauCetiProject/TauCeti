/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Local algebras essentially of finite type

An `R`-algebra `S` essentially of finite type is a localization of the finite type subalgebra
`Algebra.EssFiniteType.subalgebra R S`. When `S` is local, it is the localization of that
subalgebra at a prime: the contraction of the maximal ideal of `S`. This presents `S` as the
local ring of a finite type `R`-algebra at a point, the setting of the local criteria for
smoothness and regularity.

## Main results

* `Algebra.EssFiniteType.mem_submonoid_iff`: membership in `Algebra.EssFiniteType.submonoid` is
  being a unit of `S`.
* `Algebra.EssFiniteType.isLocalization_atPrime_subalgebra`: a local algebra essentially of
  finite type is the localization of `Algebra.EssFiniteType.subalgebra R S` at the contraction of
  its maximal ideal.
* `Algebra.EssFiniteType.isFractionRing_subalgebra`: a field essentially of finite type is the
  fraction field of `Algebra.EssFiniteType.subalgebra R S`.
-/

public section

open IsLocalRing

namespace Algebra.EssFiniteType

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] [EssFiniteType R S]
  [IsLocalRing S]

omit [IsLocalRing S] in
variable {R S} in
/-- An element of `Algebra.EssFiniteType.subalgebra R S` lies in `Algebra.EssFiniteType.submonoid`
exactly when it is a unit of `S`. -/
theorem mem_submonoid_iff {a : subalgebra R S} :
    a ∈ submonoid R S ↔ IsUnit (algebraMap (subalgebra R S) S a) := by
  rw [submonoid, Submonoid.mem_comap, IsUnit.mem_submonoid_iff]

/-- A local algebra `S` essentially of finite type over `R` is the localization of its finite type
subalgebra `Algebra.EssFiniteType.subalgebra R S` at the prime `𝔪_S ∩ subalgebra R S`. -/
theorem isLocalization_atPrime_subalgebra :
    IsLocalization.AtPrime S ((maximalIdeal S).comap (algebraMap (subalgebra R S) S)) :=
  IsLocalization.of_le (submonoid R S) _
    (fun r hr h ↦ (maximalIdeal.isMaximal S).ne_top
      (Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.map_units S ⟨r, hr⟩)))
    fun _ hr ↦ mem_submonoid_iff.mpr (not_not.mp ((mem_maximalIdeal _).not.mp hr))

end Algebra.EssFiniteType

namespace Algebra.EssFiniteType

variable (R S : Type*) [CommRing R] [Field S] [Algebra R S] [EssFiniteType R S]

/-- A field `S` essentially of finite type over `R` is the fraction field of its finite type
subalgebra `Algebra.EssFiniteType.subalgebra R S`. -/
theorem isFractionRing_subalgebra : IsFractionRing (subalgebra R S) S :=
  -- `S` is the localization at a submonoid of nonzero elements, and every nonzero element of the
  -- subalgebra is a unit of the field `S`.
  IsLocalization.of_le (submonoid R S) _
    (fun a ha ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦ by
      simpa [h0] using mem_submonoid_iff.mp ha)
    (fun a ha ↦ ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ S)).mpr
      (nonZeroDivisors.ne_zero ha)).isUnit)

end Algebra.EssFiniteType
