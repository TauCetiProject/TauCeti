/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.CyclotomicLogarithm
public import TauCeti.RingTheory.Perfectoid.AMax.Invariants

/-!
# The presentation `B⁺_max[1/t]` of `B_max` and its Frobenius

Let `S` be a perfect ring of characteristic `p` and `ε : S`. This file defines the presentation
`B_max = B⁺_max[1/t]` of Colmez's period ring at the cyclotomic period `t = log[ε]`, the image in
main's `BMaxPlus p ε` of `cyclotomicLogarithm p ε` under `toBMaxPlus`. It is Colmez's period ring
only when `ε` comes from a compatible system of primitive `p`-power roots of unity; for other `ε`
it is just the localization (for `ε = 1`, `t = 0` and the ring is zero).

Since `φ(t) = p t` (`wittFrobenius_cyclotomicLogarithm`) and `p` is a unit of `B⁺_cris`, the
Frobenius image of `t` is a unit of `B⁺_cris[1/t]`; this discharges the hypothesis of main's
`bMaxAwayFrobenius`, so Frobenius extends to `B_max` for every `ε`. Over the tilt of a
`p`-adically complete domain, `t` is a nonzerodivisor of `B⁺_max`, so `B⁺_max → B_max` is
injective.

## Main definitions

* `TauCeti.Perfectoid.bCrisPlusPeriod`: the period `t = log[ε]` in `B⁺_cris = A_cris[1/p]`.
* `TauCeti.Perfectoid.BMaxAwayPeriod`: the presentation `B_max = B⁺_max[1/t]`.
* `TauCeti.Perfectoid.BMaxAwayPeriod.frobenius`: the Frobenius endomorphism of `B_max`.
* `TauCeti.Perfectoid.BMaxAwayPeriod.ofBCrisAwayPeriod`: the comparison map `B⁺_cris[1/t] → B_max`.
* `TauCeti.Perfectoid.BMaxAwayPeriod.frobeniusEqLocusEquiv`: `(B⁺_cris[1/t])^{φ=1} ≃+* B_max^{φ=1}`.

## Main results

* `TauCeti.Perfectoid.awayNatCastMap_wittFrobenius_bCrisPlusPeriod`: `φ(t) = p t` in `B⁺_cris`.
* `TauCeti.Perfectoid.frobenius_toBMaxPlus_bCrisPlusPeriod`: `φ(t) = p t` in `B⁺_max`.
* `TauCeti.Perfectoid.BMaxAwayPeriod.frobenius_algebraMap`,
  `TauCeti.Perfectoid.BMaxAwayPeriod.frobenius_period`:
  the Frobenius of `B_max` extends that of `B⁺_max` and satisfies `φ(t) = p t`.
* `TauCeti.Perfectoid.BMaxAwayPeriod.frobenius_ofBCrisAwayPeriod`: `ofBCrisAwayPeriod`
  intertwines the two Frobenius maps.
* `TauCeti.Perfectoid.BMaxAwayPeriod.algebraMap_injective`: `B⁺_max → B_max` is injective.

## Implementation notes

Like main's `AMax p ε` and `BMaxPlus p ε`, this is the presentation attached to `ε`; the
generator-free carrier of PadicPeriodRings §5.2 (localization at the whole period line) is to be
identified with it. Galois actions are not treated here.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), §III.2.
* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), §§2.3–4.1.

## Provenance

Original formalization built on `TauCeti.RingTheory.Perfectoid.AMax.Invariants` and
`TauCeti.RingTheory.Perfectoid.AMax.CyclotomicLogarithm`.
-/

public section

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  [Algebra ℤ_[p] (WittVector p S)]

section General

variable (ε : S)

local notation "W" => WittVector p S
local notation "Dhat" => periodPDEnvelopeCompletion p W (xi p ε)
-- The `S`-general presentation `B⁺_cris = D̂[1/p]`, not main's tilt-specific `BCrisPlus`.
local notation "BCrisPlus" => Localization.Away (p : Dhat)
local notation "φACris" => periodPDEnvelopeCompletion.wittFrobenius p S (xi p ε)

/-- The cyclotomic period `t = log[ε]` in `B⁺_cris = A_cris[1/p]`. -/
noncomputable def bCrisPlusPeriod : BCrisPlus :=
  algebraMap Dhat BCrisPlus (cyclotomicLogarithm p ε)

/-- Defining equation of `bCrisPlusPeriod`. -/
theorem bCrisPlusPeriod_def :
    bCrisPlusPeriod p ε = algebraMap Dhat BCrisPlus (cyclotomicLogarithm p ε) :=
  (rfl)

/-- Frobenius multiplies the period of `B⁺_cris` by `p`. -/
theorem awayNatCastMap_wittFrobenius_bCrisPlusPeriod :
    Localization.awayNatCastMap p φACris (bCrisPlusPeriod p ε) = p * bCrisPlusPeriod p ε := by
  rw [bCrisPlusPeriod_def, Localization.awayNatCastMap_algebraMap,
    wittFrobenius_cyclotomicLogarithm, map_mul, map_natCast]

/-- The Frobenius image of `t` is a unit of `B⁺_cris[1/t]`, since it is `p t`. -/
theorem isUnit_frobenius_bCrisPlusPeriod :
    IsUnit (algebraMap BCrisPlus (Localization.Away (bCrisPlusPeriod p ε))
      (Localization.awayNatCastMap p φACris (bCrisPlusPeriod p ε))) := by
  have hp : IsUnit (p : BCrisPlus) := by
    simpa only [map_natCast] using
      IsLocalization.Away.algebraMap_isUnit (S := BCrisPlus) (p : Dhat)
  rw [awayNatCastMap_wittFrobenius_bCrisPlusPeriod, map_mul]
  refine IsUnit.mul ?_ (IsLocalization.Away.algebraMap_isUnit _)
  simpa only [map_natCast] using
    hp.map (algebraMap BCrisPlus (Localization.Away (bCrisPlusPeriod p ε)))

/-- Frobenius multiplies the period `t` of `B⁺_max` by `p`. -/
theorem frobenius_toBMaxPlus_bCrisPlusPeriod :
    BMaxPlus.frobenius p ε (toBMaxPlus p ε (bCrisPlusPeriod p ε)) =
      p * toBMaxPlus p ε (bCrisPlusPeriod p ε) := by
  rw [frobenius_toBMaxPlus, awayNatCastMap_wittFrobenius_bCrisPlusPeriod, map_mul, map_natCast]

/-- The presentation `B⁺_max[1/t]` of Colmez's `B_max` at the period `t = log[ε]`. It is the
period ring when `ε` is a compatible system of primitive `p`-power roots of unity. -/
noncomputable abbrev BMaxAwayPeriod :=
  Localization.Away (toBMaxPlus p ε (bCrisPlusPeriod p ε))

namespace BMaxAwayPeriod

/-- The period `t` is a unit of `B_max`. -/
theorem isUnit_period :
    IsUnit (algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε)
      (toBMaxPlus p ε (bCrisPlusPeriod p ε))) :=
  IsLocalization.Away.algebraMap_isUnit _

/-- The Frobenius endomorphism of `B_max`, extending `BMaxPlus.frobenius`. -/
noncomputable def frobenius : BMaxAwayPeriod p ε →+* BMaxAwayPeriod p ε :=
  bMaxAwayFrobenius p ε (bCrisPlusPeriod p ε) (isUnit_frobenius_bCrisPlusPeriod p ε)

/-- `BMaxAwayPeriod.frobenius` is main's `bMaxAwayFrobenius` at the period `t`. -/
theorem frobenius_def : frobenius p ε =
    bMaxAwayFrobenius p ε (bCrisPlusPeriod p ε) (isUnit_frobenius_bCrisPlusPeriod p ε) := (rfl)

/-- `BMaxAwayPeriod.frobenius` extends `BMaxPlus.frobenius` along `algebraMap`. -/
@[simp]
theorem frobenius_algebraMap (y : BMaxPlus p ε) :
    frobenius p ε (algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε) y) =
      algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε) (BMaxPlus.frobenius p ε y) :=
  bMaxAwayFrobenius_algebraMap p ε _ _ y

/-- Frobenius multiplies the period `t` of `B_max` by `p`. -/
theorem frobenius_period :
    frobenius p ε (algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε)
        (toBMaxPlus p ε (bCrisPlusPeriod p ε))) =
      p * algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε)
        (toBMaxPlus p ε (bCrisPlusPeriod p ε)) := by
  rw [frobenius_algebraMap, frobenius_toBMaxPlus_bCrisPlusPeriod, map_mul, map_natCast]

/-- The comparison map `B⁺_cris[1/t] →+* B_max` induced by `toBMaxPlus`. -/
noncomputable def ofBCrisAwayPeriod :
    Localization.Away (bCrisPlusPeriod p ε) →+* BMaxAwayPeriod p ε :=
  Localization.awayMap (toBMaxPlus p ε) (bCrisPlusPeriod p ε)

/-- `ofBCrisAwayPeriod` intertwines the Frobenius of `B⁺_cris[1/t]` with that of `B_max`. -/
theorem frobenius_ofBCrisAwayPeriod (x : Localization.Away (bCrisPlusPeriod p ε)) :
    frobenius p ε (ofBCrisAwayPeriod p ε x) = ofBCrisAwayPeriod p ε
      (bCrisAwayFrobenius p ε (bCrisPlusPeriod p ε) (isUnit_frobenius_bCrisPlusPeriod p ε) x) :=
  bMaxAwayFrobenius_awayMap_toBMaxPlus p ε _ _ x

/-- The Frobenius-fixed subrings of `B⁺_cris[1/t]` and `B_max` are isomorphic via
`ofBCrisAwayPeriod`. -/
noncomputable def frobeniusEqLocusEquiv :
    (bCrisAwayFrobenius p ε (bCrisPlusPeriod p ε)
        (isUnit_frobenius_bCrisPlusPeriod p ε)).eqLocus (RingHom.id _) ≃+*
      (frobenius p ε).eqLocus (RingHom.id (BMaxAwayPeriod p ε)) :=
  bMaxAwayFrobeniusEqLocusEquiv p ε _ _

end BMaxAwayPeriod

end General

section Tilt

variable {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)] [IsAdicComplete (Ideal.span {(p : A)}) A]
  [Algebra ℤ_[p] (WittVector p (PreTilt A p))]

/-- The map `B⁺_max → B_max` is injective when `A` is a domain, `ξ` is regular modulo `p` and
generates the kernel of Fontaine's map, and `ε ^ (1 / p)` does not untilt to `1`. -/
theorem BMaxAwayPeriod.algebraMap_injective [IsDomain A] (ε : PreTilt A p)
    (hξ : IsSMulRegular (WittVector p (PreTilt A p) ⧸ Ideal.span {(p : WittVector p (PreTilt A p))})
      (xi p ε))
    (hker : RingHom.ker (WittVector.fontaineTheta A p) = Ideal.span {xi p ε})
    (hε : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε) ≠ 1) :
    Function.Injective (algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε)) := by
  have h : toBMaxPlus p ε (bCrisPlusPeriod p ε) ∈ nonZeroDivisors (BMaxPlus p ε) := by
    rw [bCrisPlusPeriod_def]
    exact toBMaxPlus_cyclotomicLogarithm_mem_nonZeroDivisors p ε hξ hker hε
  exact IsLocalization.injective _ (Submonoid.powers_le.mpr h)

end Tilt

end TauCeti.Perfectoid
