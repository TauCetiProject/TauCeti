/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.RingTheory.SerreCondition.Normal
import Mathlib.RingTheory.Localization.AsSubring
import TauCeti.RingTheory.Localization.Normal
import TauCeti.RingTheory.Localization.TensorProduct

/-!
# Normality across a reduced principal divisor

Let `x` be a nonzerodivisor in a ring `R`, with reduced quotient `R ⧸ (x)`. Integral
closedness of `R[1/x]` in its total ring of fractions implies integral closedness of `R`.
For a Noetherian local ring, normality of `Spec R[1/x]` consequently implies that `R` is
an integrally closed domain. The localization need not be a domain in the hypotheses.

These are the local algebra inputs to the normality criterion for a flat family over a
discrete valuation ring with normal generic fibre and reduced special fibre. They use
`IsIntegrallyClosedIn.of_isLocalization_away` to extend across the divisor, and Serre's
criterion to pass from normality of the generic open to integral closedness in its total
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

namespace IsLocalRing

/-- A Noetherian local ring is an integrally closed domain if a nonzerodivisor cuts out a
reduced divisor and its complement is normal. Normality of the complement means that all
its local rings are integrally closed domains; the complement itself need not be assumed
to be integral or connected. -/
theorem isDomain_and_isIntegrallyClosed_of_normal_localization_away
    {R S : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing S] [Algebra R S] {x : R} (hx : x ∈ R⁰)
    [IsReduced (R ⧸ Ideal.span {x})] [IsLocalization.Away x S]
    (hS : ∀ (p : Ideal S) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p)) :
    IsDomain R ∧ IsIntegrallyClosed R := by
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing (Submonoid.powers x) S inferInstance
  have hR₁ := TauCeti.satisfiesSerreR_one_of_forall_isIntegrallyClosed hS
  have hS₂ := TauCeti.satisfiesSerreS_two_of_forall_isIntegrallyClosed hS
  have : IsIntegrallyClosed S :=
    TauCeti.isIntegrallyClosed_of_satisfiesSerreR_one_of_satisfiesSerreS_two hR₁ hS₂
  have : IsReduced S :=
    TauCeti.isReduced_iff_satisfiesSerreR_zero_and_satisfiesSerreS_one.mpr
      ⟨hR₁.mono zero_le_one, hS₂.mono one_le_two⟩
  have : IsReduced R := isReduced_of_injective (algebraMap R S)
    (IsLocalization.injective S (Submonoid.powers_le.mpr hx))
  have : IsIntegrallyClosed R := IsIntegrallyClosed.of_isLocalization_away (S := S) hx
  exact ⟨isDomain_of_isIntegrallyClosed, inferInstance⟩

end IsLocalRing

namespace TauCeti

open scoped TensorProduct

/-- Normality extends across a reduced principal divisor cut out by a nonzerodivisor in a
Noetherian ring. The conclusion is normality at every prime, so neither the ring nor the
complement is required to be a domain. -/
theorem forall_isDomain_and_isIntegrallyClosed_of_normal_localization_away
    {R S : Type*} [CommRing R] [IsNoetherianRing R] [CommRing S] [Algebra R S]
    {x : R} (hx : x ∈ R⁰) [IsReduced (R ⧸ Ideal.span {x})] [IsLocalization.Away x S]
    (hS : ∀ (p : Ideal S) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (p : Ideal R) [p.IsPrime] :
    IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) := by
  let A := Localization.AtPrime p
  have hquot : IsReduced (A ⧸ (Ideal.span {x}).map (algebraMap R A)) := by
    exact isReduced_localizationPreserves
      (Algebra.algebraMapSubmonoid (R ⧸ Ideal.span {x}) p.primeCompl) _ inferInstance
  have hspan : (Ideal.span {x}).map (algebraMap R A) = Ideal.span {algebraMap R A x} := by
    rw [Ideal.map_span, Set.image_singleton]
  have : IsReduced (A ⧸ Ideal.span {algebraMap R A x}) := hspan ▸ hquot
  have hnormal := RingEquiv.forall_isDomain_and_isIntegrallyClosed
    (Algebra.TensorProduct.lid R S).toRingEquiv.symm hS
  have hAS := forall_isDomain_and_isIntegrallyClosed_tensorProduct_of_isLocalization
    (k := R) (A := R) (B := S) p.primeCompl A hnormal
  exact IsLocalRing.isDomain_and_isIntegrallyClosed_of_normal_localization_away
    (S := A ⊗[R] S) (IsLocalization.nonZeroDivisors_le_comap p.primeCompl A hx) hAS

end TauCeti
