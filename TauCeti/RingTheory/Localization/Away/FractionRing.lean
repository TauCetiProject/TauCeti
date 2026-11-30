/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# The localization away from a non-zero-divisor, inside a fraction ring

Let `R` be a commutative semiring with total ring of fractions `K` (any commutative semiring with
`IsFractionRing R K`, as in Mathlib's `IsFractionRing` API) and let `f` be a non-zero-divisor of
`R`; for a domain, any nonzero `f` (`mem_nonZeroDivisors_of_ne_zero`). The localization
`Localization.Away f` maps to `K`, and `K` is again its fraction ring. This is the
analogue for `Localization.Away` of `TauCeti/RingTheory/Localization/AtPrime/FractionRing.lean`,
built the same way from `IsLocalization.localizationAlgebraOfSubmonoidLe`, here for the inequality
`Submonoid.powers f ≤ nonZeroDivisors R` given by `Submonoid.powers_le`.

Unlike the prime case, the construction needs the hypothesis that `f` is a non-zero-divisor (for
`f = 0` the localization is the zero ring, which has no map to a nontrivial `K`), so the
declarations below are a `def` and theorems about it rather than global instances. A consumer
installs them locally.

Mathlib's `IsFractionRing.isFractionRing_of_isLocalization`, which would give `isFractionRing`, is
stated only for commutative rings, so `isFractionRing` follows its proof directly.

## Main declarations

* `Localization.Away.algebraOfIsFractionRing : Algebra (Localization.Away f) K`, the lift of
  `algebraMap R K` along the localization;
* `Localization.Away.isScalarTower_of_isFractionRing : IsScalarTower R (Localization.Away f) K`,
  saying that lift extends `algebraMap R K`;
* `Localization.Away.isFractionRing : IsFractionRing (Localization.Away f) K`.
-/

public section

namespace Localization.Away

variable {R : Type*} [CommSemiring R] (K : Type*) [CommSemiring K] [Algebra R K]
  [IsFractionRing R K] {f : R}

/-- For a non-zero-divisor `f` of `R`, the localization `R_f` maps to any fraction ring `K` of
`R`: the `Algebra` structure lifting `algebraMap R K`, which inverts the powers of `f` because they
are non-zero-divisors. -/
noncomputable abbrev algebraOfIsFractionRing (hf : f ∈ nonZeroDivisors R) :
    Algebra (Localization.Away f) K :=
  IsLocalization.localizationAlgebraOfSubmonoidLe _ _ _ _ (Submonoid.powers_le.mpr hf)

/-- The map `algebraOfIsFractionRing` from `R_f` to a fraction ring `K` of `R` extends
`algebraMap R K`. -/
theorem isScalarTower_of_isFractionRing (hf : f ∈ nonZeroDivisors R) :
    letI := algebraOfIsFractionRing K hf
    IsScalarTower R (Localization.Away f) K :=
  IsLocalization.localization_isScalarTower_of_submonoid_le _ _ _ _ _

/-- Along `algebraOfIsFractionRing`, a fraction ring `K` of a commutative semiring `R` is a
fraction ring of the localization `R_f` away from a non-zero-divisor `f`. -/
theorem isFractionRing (hf : f ∈ nonZeroDivisors R) :
    letI := algebraOfIsFractionRing K hf
    IsFractionRing (Localization.Away f) K := by
  let := algebraOfIsFractionRing K hf
  have := isScalarTower_of_isFractionRing K hf
  have hle := Submonoid.powers_le.mpr hf
  -- `K` localizes `R_f` at the image of `nonZeroDivisors R`; every non-zero-divisor `x` of `R_f`
  -- divides an element of that image, the numerator `y` of `x = y / s`.
  have := IsLocalization.isLocalization_of_submonoid_le (Localization.Away f) K _ _ hle
  refine IsLocalization.isLocalization_of_is_exists_mul_mem K _ _
    (IsLocalization.map_nonZeroDivisors_le (.powers f) _) ?_
  intro ⟨x, hx⟩
  obtain ⟨⟨y, s⟩, e⟩ := IsLocalization.surj (.powers f) x
  refine ⟨algebraMap R _ s, y, ?_, by simp [mul_comm, e]⟩
  rw [SetLike.mem_coe, mem_nonZeroDivisors_iff_right]
  intro z hz
  apply (IsLocalization.to_map_eq_zero_iff (Localization.Away f) hle).mp
  apply mem_nonZeroDivisors_iff_right.mp hx
  apply (IsLocalization.map_units _ s).mul_left_inj.mp
  simp [mul_assoc, e, ← map_mul, hz]

end Localization.Away

end
