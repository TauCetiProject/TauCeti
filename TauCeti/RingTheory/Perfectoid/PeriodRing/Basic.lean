/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Perfectoid.FontaineTheta
public import TauCeti.NumberTheory.Padics.FractionField
public import TauCeti.RingTheory.Localization.Away.NatCast.Algebra
public import TauCeti.RingTheory.Perfectoid.PreTilt.PadicInt
public import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope

/-!
# The crystalline and maximal plus period rings of an untilt

Let `R` be a `p`-adically complete ring in which `p` is not a unit, `A_inf = W(R♭)`, and
`θ : A_inf → R` Fontaine's map. This file defines the period rings `A_cris`, `B⁺_cris`, `A_max` and
`B⁺_max` of `R`. They depend only on `p` and `R`: the constructions take the ideal `ker θ`, and
neither a generator of `ker θ` nor a system of `p`-power roots of unity occurs in them.

For a generator `ξ` of `ker θ`, the ring `A_cris` is presented by
`periodPDEnvelopeOfIdeal.Completion.presentation`, as the completed divided-power envelope
`periodPDEnvelopeCompletion p A_inf ξ`, and `A_max` is the completion of `A_inf[ξ/p]` by
`periodMaxEnvelopeOfIdeal_eq_adjoin_of_span_singleton`.

## Main definitions

* `ACris p R`, `BCrisPlus p R`: the completed divided-power envelope of `ker θ`, and its
  localization at `p`.
* `AMax p R`, `BMaxPlus p R`: the completion of `A_inf[ker θ / p]`, and its localization at `p`.
* `toAMax p R`, `toBMaxPlus p R`: the comparison maps `A_cris → A_max` and `B⁺_cris → B⁺_max`.

## Provenance

The `ℚ_[p]`-algebra structure on `B⁺_cris` follows David Loeffler's TauCeti pull request #67228.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), §§2.2–2.3.
* P. Colmez, *Espaces de Banach de dimension finie*, J. Inst. Math. Jussieu **1** (2002), 331–439,
  §8.5.
-/

public noncomputable section

open _root_.WittVector

open scoped TauCeti.Perfectoid.ACris

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]

/-- The integral crystalline period ring `A_cris` of `R`: the `p`-adic completion of the
divided-power envelope `A_inf[x ^ n / n! | x ∈ ker θ]`.

Roadmap section: PadicPeriodRings §4.3. -/
abbrev ACris := periodPDEnvelopeOfIdeal.Completion p (RingHom.ker (fontaineTheta R p))

/-- The ring `B⁺_cris = A_cris[1/p]` of `R`.

Roadmap section: PadicPeriodRings §5.1. -/
abbrev BCrisPlus := Localization.Away (p : ACris p R)

/-- The integral maximal period ring `A_max` of `R`: the `p`-adic completion of
`A_inf[x / p | x ∈ ker θ]`.

Roadmap section: PadicPeriodRings §5.2. -/
abbrev AMax := periodMaxEnvelopeOfIdeal.Completion p (RingHom.ker (fontaineTheta R p))

/-- The ring `B⁺_max = A_max[1/p]` of `R`.

Roadmap section: PadicPeriodRings §5.2. -/
abbrev BMaxPlus := Localization.Away (p : AMax p R)

/-- The rational scalars of `B⁺_cris = A_cris[1/p]`, extending the `p`-adic integer scalars of
`A_cris`. -/
instance BCrisPlus.instAlgebraPadic : Algebra ℚ_[p] (BCrisPlus p R) :=
  Localization.awayNatCastAlgebra ℤ_[p] ℚ_[p] p (ACris p R)

instance BCrisPlus.instIsScalarTowerPadic : IsScalarTower ℤ_[p] ℚ_[p] (BCrisPlus p R) :=
  Localization.isScalarTower_awayNatCastAlgebra ℤ_[p] ℚ_[p] p (ACris p R)

/-- The scalar multiplication of `ℚ_p` on `B⁺_cris`, a projection of the algebra structure above. It
is declared for elaboration speed: without it, the search for `SMul ℚ_[p] (BCrisPlus p R)` first
tries the normed structures on the completion `ACris p R`, and uses more than half of the default
heartbeat limit for one instance. -/
instance BCrisPlus.instSMulPadic : SMul ℚ_[p] (BCrisPlus p R) :=
  (BCrisPlus.instAlgebraPadic p R).toSMul

/-- The `ℚ_p`-vector space structure of `B⁺_cris`, a projection of the algebra structure above. It
is declared for the same reason as `BCrisPlus.instSMulPadic`. -/
instance BCrisPlus.instModulePadic : Module ℚ_[p] (BCrisPlus p R) :=
  (BCrisPlus.instAlgebraPadic p R).toModule

/-- The rational scalars of `B⁺_max = A_max[1/p]`, extending the `p`-adic integer scalars of
`A_max`. -/
instance BMaxPlus.instAlgebraPadic : Algebra ℚ_[p] (BMaxPlus p R) :=
  Localization.awayNatCastAlgebra ℤ_[p] ℚ_[p] p (AMax p R)

instance BMaxPlus.instIsScalarTowerPadic : IsScalarTower ℤ_[p] ℚ_[p] (BMaxPlus p R) :=
  Localization.isScalarTower_awayNatCastAlgebra ℤ_[p] ℚ_[p] p (AMax p R)

/-- The scalar multiplication of `ℚ_p` on `B⁺_max`, a projection of the algebra structure above. It
is declared because without it the search for `SMul ℚ_[p] (BMaxPlus p R)` first tries the normed
structures on the completion `AMax p R`, and fails at the default heartbeat limit for instances. -/
instance BMaxPlus.instSMulPadic : SMul ℚ_[p] (BMaxPlus p R) :=
  (BMaxPlus.instAlgebraPadic p R).toSMul

/-- The `ℚ_p`-vector space structure of `B⁺_max`, a projection of the algebra structure above. It is
declared for the same reason as `BMaxPlus.instSMulPadic`: otherwise the search fails at the default
heartbeat limit for instances. -/
instance BMaxPlus.instModulePadic : Module ℚ_[p] (BMaxPlus p R) :=
  (BMaxPlus.instAlgebraPadic p R).toModule

/-- The comparison map `A_cris → A_max`, induced by the inclusion
`A_inf[x ^ n / n! | x ∈ ker θ] ⊆ A_inf[x / p | x ∈ ker θ]`. -/
def toAMax : ACris p R →ₐ[WittVector p (PreTilt R p)] AMax p R :=
  periodPDEnvelopeOfIdeal.completionToMax p _

/-- `toAMax` is the completion of the inclusion of envelopes. -/
theorem toAMax_def :
    toAMax p R = periodPDEnvelopeOfIdeal.completionToMax p (RingHom.ker (fontaineTheta R p)) :=
  (rfl)

/-- The comparison map `B⁺_cris → B⁺_max`, obtained from `toAMax` by inverting `p`. -/
def toBMaxPlus : BCrisPlus p R →ₐ[ℚ_[p]] BMaxPlus p R :=
  Localization.awayNatCastMapₐ ℚ_[p] p ((toAMax p R).restrictScalars ℤ_[p])

/-- `toBMaxPlus` is the localization of `toAMax` at `p`. -/
theorem toBMaxPlus_def :
    toBMaxPlus p R =
      Localization.awayNatCastMapₐ ℚ_[p] p ((toAMax p R).restrictScalars ℤ_[p]) := (rfl)

@[simp]
theorem toBMaxPlus_algebraMap (x : ACris p R) :
    toBMaxPlus p R (algebraMap (ACris p R) (BCrisPlus p R) x) =
      algebraMap (AMax p R) (BMaxPlus p R) (toAMax p R x) := by
  simp [toBMaxPlus]

end TauCeti.Perfectoid
