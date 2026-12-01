/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization

/-!
# Associated primes and localization at a prime

For a module `M` over a commutative ring `R` and a finitely generated prime `p`, this file
characterises when the maximal ideal of a localization `Rₚ` of `R` at `p` is an associated prime
of a localization `Mₚ` of `M` at `p`.

## Main results

* `TauCeti.maximalIdeal_mem_associatedPrimes_iff_of_isLocalizedModule`: the maximal ideal of `Rₚ`
  is associated to `Mₚ` exactly when `p` is an associated prime of `M`.
-/

public section

open IsLocalRing Module Module.associatedPrimes

namespace TauCeti

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {Rₚ : Type*} [CommRing Rₚ] [Algebra R Rₚ] [IsLocalRing Rₚ]
  {Mₚ : Type*} [AddCommGroup Mₚ] [Module R Mₚ] [Module Rₚ Mₚ] [IsScalarTower R Rₚ Mₚ]

/-- Let `p` be a finitely generated prime of `R`, let `Rₚ` be a localization of `R` at `p` and let
`f : M →ₗ[R] Mₚ` be a localization of `M` at `p`. The maximal ideal of `Rₚ` is an associated
prime of `Mₚ` exactly when `p` is an associated prime of `M`. This upgrades Mathlib's
`Module.associatedPrimes.mem_associatedPrimes_atPrime_of_mem_associatedPrimes` to an iff; the
finite generation of `p` is automatic when `R` is Noetherian. -/
theorem maximalIdeal_mem_associatedPrimes_iff_of_isLocalizedModule {p : Ideal R} [p.IsPrime]
    [IsLocalization.AtPrime Rₚ p] (f : M →ₗ[R] Mₚ) [IsLocalizedModule p.primeCompl f]
    (hp : p.FG) :
    maximalIdeal Rₚ ∈ associatedPrimes Rₚ Mₚ ↔ p ∈ associatedPrimes R M := by
  -- `Ideal.under` is an abbreviation for `Ideal.comap` along `algebraMap`.
  have h : (maximalIdeal Rₚ).comap (algebraMap R Rₚ) = p :=
    IsLocalization.AtPrime.under_maximalIdeal Rₚ p ‹_›
  refine ⟨fun hm ↦ h ▸ ?_, fun hm ↦ ?_⟩
  · exact comap_mem_associatedPrimes_of_mem_associatedPrimes_of_isLocalizedModule_of_fg
      p.primeCompl f _ hm (h ▸ hp)
  · exact mem_associatedPrimes_of_comap_mem_associatedPrimes_of_isLocalizedModule
      p.primeCompl f _ (h ▸ hm)

end TauCeti
