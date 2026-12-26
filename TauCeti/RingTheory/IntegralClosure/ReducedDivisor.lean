/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.AsSubring

/-!
# Normality across a reduced principal divisor

Let `x` be a nonzerodivisor in a ring `R`, with reduced quotient `R ⧸ (x)`. Integral
closedness of `R[1/x]` in its total ring of fractions implies integral closedness of `R`.
No domain or Noetherian hypothesis is needed.

This is the integral-closure input to the normality criterion for a flat family over a
discrete valuation ring with normal generic fibre and reduced special fibre. It combines
`IsIntegrallyClosedIn.of_isLocalization_away` with integral-closure composition in the total
ring of fractions.
-/

public section

open scoped nonZeroDivisors

namespace IsIntegrallyClosed

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {x : R}

/-- If a nonzerodivisor cuts out a reduced divisor and the localization away from it is
integrally closed in its total ring of fractions, then the original ring is integrally
closed in its total ring of fractions. No domain or Noetherian hypothesis is needed. -/
theorem of_isLocalization_away (hx : x ∈ R⁰) [IsReduced (R ⧸ Ideal.span {x})]
    [IsLocalization.Away x S] [IsIntegrallyClosed S] : IsIntegrallyClosed R := by
  let K := FractionRing R
  have hM : Submonoid.powers x ≤ R⁰ := Submonoid.powers_le.mpr hx
  let f : S →ₐ[R] K := Localization.mapToFractionRing K (Submonoid.powers x) S hM
  let : Algebra S K := f.toRingHom.toAlgebra
  have : IsScalarTower R S K := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
  have : IsFractionRing S K :=
    IsFractionRing.isFractionRing_of_isLocalization (Submonoid.powers x) S K hM
  have : IsIntegrallyClosedIn R S := IsIntegrallyClosedIn.of_isLocalization_away hx
  have : IsIntegrallyClosedIn S K :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mp inferInstance
  exact (isIntegrallyClosed_iff_isIntegralClosure K).mpr <|
    IsIntegralClosure.of_isIntegralClosure_of_isIntegrallyClosedIn R R S K

end IsIntegrallyClosed
