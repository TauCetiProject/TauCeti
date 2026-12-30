/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Localization.FractionRing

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

`isFractionRing` applies `Submonoid.isFractionRing_of_isLocalization`, the semiring
version of Mathlib's `IsFractionRing.isFractionRing_of_isLocalization`.

## Main declarations

* `Localization.Away.algebraOfIsFractionRing : Algebra (Localization.Away f) K`, the lift of
  `algebraMap R K` along the localization;
* `Localization.Away.isScalarTower_of_isFractionRing : IsScalarTower R (Localization.Away f) K`,
  saying that lift extends `algebraMap R K`;
* `Localization.Away.isFractionRing : IsFractionRing (Localization.Away f) K`;
* `IsLocalization.Away.isFractionRing_of_forall_dvd_pow`: if every non-zero-divisor of `R` divides a
  power of `f`, the localization of `R` away from `f` is itself a fraction ring of `R`.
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
    IsFractionRing (Localization.Away f) K :=
  letI := algebraOfIsFractionRing K hf
  haveI := isScalarTower_of_isFractionRing K hf
  (Submonoid.powers f).isFractionRing_of_isLocalization _ _

end Localization.Away

/-- If every non-zero-divisor of `R` divides a power of the non-zero-divisor `f`, then the
localization of `R` away from `f` is a fraction ring of `R`. -/
theorem IsLocalization.Away.isFractionRing_of_forall_dvd_pow {R C : Type*} [CommSemiring R]
    [CommSemiring C] [Algebra R C] {f : R} [IsLocalization.Away f C] (hf : f ∈ nonZeroDivisors R)
    (hdvd : ∀ a ∈ nonZeroDivisors R, ∃ n : ℕ, a ∣ f ^ n) : IsFractionRing R C :=
  IsLocalization.of_le_of_exists_dvd (.powers f) _ (Submonoid.powers_le.mpr hf) fun a ha ↦
    have ⟨n, hn⟩ := hdvd a ha
    ⟨f ^ n, pow_mem (Submonoid.mem_powers f) n, hn⟩

end
