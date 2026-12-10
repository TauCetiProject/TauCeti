/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.RingTheory.PruferDomain.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import Mathlib.RingTheory.Localization.AsSubring
import TauCeti.RingTheory.PruferDomain.Localization
import TauCeti.RingTheory.Valuation.ValuationRing.Criterion
import TauCeti.RingTheory.Valuation.ValuationRing.Overring

/-!
# Overrings and integral closures of Prüfer domains

An *overring* of a domain `R` with fraction field `K` is a ring between `R` and `K`, that is, an
`R`-subalgebra of `K`. This file shows that a domain is a Prüfer domain exactly when all its
overrings are Prüfer domains, exactly when all its overrings are integrally closed, and that the
integral closure of a Prüfer domain in a field is a Prüfer domain (Krull).

Both results reduce to valuation rings through the local criterion
`TauCeti.IsPruferDomain.of_valuationRing_localization`. For an overring `T` and a maximal ideal
`N` of `T`, the localization `T_N` contains `R_P` for `P = N ∩ R`, so it is a valuation ring
(`Ideal.valuationRing_localizationAtPrime_of_under`). Conversely, if all overrings are integrally
closed, then for a maximal ideal `M` of `R` the local ring `R_M`, realized as an overring, has
only integrally closed overrings, so it is a valuation ring
(`TauCeti.valuationRing_of_forall_isIntegrallyClosed`). For the integral closure, and more
generally for an integrally closed domain `C` algebraic over `R`, the localization `C_M` at a
maximal ideal is an integrally closed local domain algebraic over the valuation ring `R_P`, so it
is a valuation ring by Kaplansky's criterion (`ValuationRing.of_isAlgebraic`).

## Main statements

* `TauCeti.IsPruferDomain.isIntegrallyClosed`: a Prüfer domain is integrally closed.
* `TauCeti.isPruferDomain_tfae_overring`: `R` is a Prüfer domain exactly when every overring of
  `R` is a Prüfer domain, exactly when every overring of `R` is integrally closed.
* `TauCeti.IsPruferDomain.of_isAlgebraic`: an integrally closed domain that is algebraic over a
  Prüfer domain `R`, and into which `R` maps injectively, is a Prüfer domain.
* `TauCeti.isPruferDomain_integralClosure`: the integral closure of a Prüfer domain `R` in a field
  `L` into which `R` maps injectively is a Prüfer domain.

## References

* F. Gotti, *Ideal theory and Prüfer domains: Prüfer domains II*, lecture notes, MIT,
  Proposition 4 and Theorems 7 and 9.
-/

public section

namespace TauCeti

variable {R : Type*} [CommRing R] [IsDomain R]

/-- A Prüfer domain is integrally closed: its localizations at maximal ideals are valuation rings,
which are integrally closed. -/
instance (priority := 100) IsPruferDomain.isIntegrallyClosed [IsPruferDomain R] :
    IsIntegrallyClosed R :=
  IsIntegrallyClosed.of_localization_maximal fun _ _ _ ↦ inferInstance

variable (R) in
/-- **Overrings of Prüfer domains.** The following are equivalent for a domain `R` with fraction
field `K`: `R` is a Prüfer domain; every overring of `R`, that is, every `R`-subalgebra of `K`, is
a Prüfer domain; every overring of `R` is integrally closed. -/
theorem isPruferDomain_tfae_overring (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] :
    List.TFAE
      [IsPruferDomain R,
        ∀ T : Subalgebra R K, IsPruferDomain T,
        ∀ T : Subalgebra R K, IsIntegrallyClosed T] := by
  tfae_have 1 → 2 := fun _ T ↦
    IsPruferDomain.of_valuationRing_localization fun N _ ↦
      N.valuationRing_localizationAtPrime_of_under (A := R) K
  tfae_have 2 → 3 := fun h T ↦ have := h T; inferInstance
  tfae_have 3 → 1 := fun h ↦ IsPruferDomain.of_valuationRing_localization fun M _ ↦ by
    -- `R_M`, realized as the overring `S` of `R`, has only integrally closed overrings
    let S := Localization.subalgebra.ofField K M.primeCompl M.primeCompl_le_nonZeroDivisors
    have : IsLocalRing S := IsLocalization.AtPrime.isLocalRing S M
    -- an `S`-subalgebra `T` of `K` is the overring `T.restrictScalars R` of `R`, with the same
    -- carrier
    have : ValuationRing S :=
      valuationRing_of_forall_isIntegrallyClosed (K := K) fun T ↦ h (T.restrictScalars R)
    let e := IsLocalization.algEquiv M.primeCompl S (Localization.AtPrime M)
    exact Function.Surjective.valuationRing e.toRingHom e.surjective
  tfae_finish

/-- **Integrally closed domains algebraic over a Prüfer domain.** Let `R` be a Prüfer domain and
`C` an integrally closed domain into which `R` maps injectively, with every element of `C`
algebraic over `R`. Then `C` is a Prüfer domain. -/
theorem IsPruferDomain.of_isAlgebraic [IsPruferDomain R] {C : Type*} [CommRing C] [IsDomain C]
    [IsIntegrallyClosed C] [Algebra R C] [FaithfulSMul R C] [Algebra.IsAlgebraic R C] :
    IsPruferDomain C :=
  IsPruferDomain.of_valuationRing_localization fun M _ ↦ by
    -- `C_M` is an integrally closed local domain, algebraic over the valuation ring `R_P`,
    -- for `P = M ∩ R`
    let := Localization.AtPrime.algebraOfLiesOver (M.under R) M
    have : IsIntegrallyClosed (Localization.AtPrime M) :=
      isIntegrallyClosed_of_isLocalization _ M.primeCompl M.primeCompl_le_nonZeroDivisors
    have : FaithfulSMul C (Localization.AtPrime M) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr
        (IsLocalization.injective _ M.primeCompl_le_nonZeroDivisors)
    have : FaithfulSMul R (Localization.AtPrime M) := .trans R C _
    have : FaithfulSMul (Localization.AtPrime (M.under R)) (Localization.AtPrime M) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr <|
        IsLocalization.injective_of_map_algebraMap_zero (M := (M.under R).primeCompl)
          (S := Localization.AtPrime (M.under R)) _ fun x hx ↦ by
          rw [← IsScalarTower.algebraMap_apply,
            map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R _)] at hx
          rw [hx, map_zero]
    have : Algebra.IsAlgebraic C (Localization.AtPrime M) :=
      IsLocalization.isAlgebraic _ M.primeCompl
    have : Algebra.IsAlgebraic R (Localization.AtPrime M) := .trans R C _
    have : Algebra.IsAlgebraic (Localization.AtPrime (M.under R)) (Localization.AtPrime M) :=
      .extendScalars (IsLocalization.injective _ (M.under R).primeCompl_le_nonZeroDivisors)
    exact ValuationRing.of_isAlgebraic (Localization.AtPrime (M.under R))

/-- **Krull's theorem.** The integral closure of a Prüfer domain `R` in a field `L` into which `R`
maps injectively is a Prüfer domain. This covers every algebraic extension `L` of the fraction
field of `R`. -/
instance isPruferDomain_integralClosure [IsPruferDomain R] (L : Type*) [Field L] [Algebra R L]
    [FaithfulSMul R L] : IsPruferDomain (integralClosure R L) :=
  have := IsIntegrallyClosed.of_isIntegrallyClosedIn (integralClosure R L) L
  have : FaithfulSMul R (integralClosure R L) := .tower_bot R _ L
  IsPruferDomain.of_isAlgebraic (R := R)

end TauCeti
